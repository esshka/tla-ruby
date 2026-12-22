# frozen_string_literal: true

module Tla
  # Builds TLA+ source text. A name between \x01 marks is a LET name that `let` can still replace with its value.
  # A \x02 mark is in each text whose evaluation can fail, as in `nil + 1`. The final text has no marks.
  module Text
    LOW_PRECEDENCE = %r{/\\|\\/|[=#<>~]|\\in|\bIF\b|\bLET\b|\\[AE]\b}

    module_function

    def atomic?(text)
      return true if text.match?(/\A(\x02?\d+|[\w\x01\x02]+|"[^"]*")\z/)
      return false unless (open = text.index(/[(\[{]|<</)) && text[0...open].match?(/\A[\w\x01\x02]*\z/)

      closed_at(text, open) == text.size
    end

    # The position after the bracket group, or groups such as f[x][y], that starts at `from`.
    def closed_at(text, from)
      depth = 0
      pos = from
      while (m = /"(?:\\.|[^"\\])*"|<<|>>|[()\[\]{}]/.match(text, pos))
        pos = m.end(0)
        next if m[0].start_with?('"')

        depth += ["(", "[", "{", "<<"].include?(m[0]) ? 1 : -1
        return pos if depth.zero? && text[pos] != "["
      end
    end

    def p(text) = atomic?(text) ? text : "(#{text})"

    # The right side of `x = ...`, which needs parentheses only for operators that bind less.
    def right(text) = atomic?(text) || !text.match?(LOW_PRECEDENCE) ? text : "(#{text})"

    def block(prefix, text) = prefix + text.gsub("\n", "\n#{' ' * prefix.delete("\x01\x02").size}")
    def bullets(items) = items.size == 1 ? items[0] : items.map { |i| block("/\\ ", i) }.join("\n")

    def choose(condition, yes, no, flat:)
      return yes if condition == "TRUE" || yes == no
      return no if condition == "FALSE"

      line = "IF #{condition} THEN #{yes} ELSE #{no}"
      return line if flat || (line.size < 80 && !line.include?("\n") && !no.start_with?("IF"))

      [block("IF ", condition), block("THEN ", yes), block("ELSE ", no)].join("\n")
    end

    def risky?(text) = text.include?("\x02") || text.include?("Assert(")

    # TLA+ skips a value that is not needed, but Ruby computes it and can fail. So `Forced` computes it first.
    def let(mark, value, body, flat:)
      uses = body.scan(mark).size
      if risky?(value) && !(uses.positive? && always_used?(mark, body))
        forced = choose("\x02Forced(#{mark})", body, flat ? "NIL" : "FALSE", flat: flat)
        return "LET #{mark} == #{value}#{flat ? ' ' : "\n"}IN #{flat ? forced : block('   ', forced).lstrip}"
      end

      case uses
      when 0 then body
      when 1 then body.gsub(/(?<=' = )#{mark}$/) { right(value) }.gsub(mark) { p(value) }
      else "LET #{mark} == #{value}#{flat ? ' ' : "\n"}IN #{flat ? body : block('   ', body).lstrip}"
      end
    end

    # True if the first test, or a body without tests, uses the name.
    def always_used?(mark, body)
      first = body.lines.first
      return first[/\AIF (.*?)( THEN |$)/, 1].then { |c| c.include?(mark) && !c.match?(%r{/\\|\\/|\\[EA]\b}) } if first.start_with?("IF ")

      !body.match?(%r{\bIF\b|\bLET\b|\\/|\\[EA]\b|\\in|LAMBDA|FALSE})
    end

    def quote(string)
      raise Unsupported, "a string with a control character is not supported" if string.match?(/[[:cntrl:]]/)

      "\"#{string.gsub(/["\\]/) { |c| "\\#{c}" }}\""
    end
  end
end
