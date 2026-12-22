# frozen_string_literal: true

module Tla
  class SyntaxError < StandardError; end

  Definition = Struct.new(:name, :params, :body, :line)
  Spec = Struct.new(:name, :constants, :variables, :defs)

  # Parses a TLA+ module into nested arrays such as [:op, "+", [:num, 1], [:id, "x"]].
  class Parser
    Token = Struct.new(:type, :text, :line, :col)
    END_TOKEN = Token.new(:end, "end of input", 0, Float::INFINITY)

    KEYWORDS = %w[
      MODULE EXTENDS CONSTANT CONSTANTS VARIABLE VARIABLES RECURSIVE LOCAL ASSUME THEOREM INSTANCE
      LET IN IF THEN ELSE CASE OTHER CHOOSE EXCEPT DOMAIN SUBSET UNION UNCHANGED ENABLED LAMBDA TRUE FALSE
    ].freeze
    SYMBOLS = %q(<=> |-> /\\ \\/ == => =< <= >= /= :> @@ << >>_ >> -> <- .. [] <> ~> ]_ ( ) [ ] { } , : . ' = # < > + - * ^ % ~ ! @ \\ _)
              .split.sort_by { |s| -s.size }.freeze
    SYNONYMS = { "\\land" => "/\\", "\\lor" => "\\/", "\\lnot" => "~", "\\neg" => "~", "/=" => "#", "=<" => "<=",
                 "\\leq" => "<=", "\\geq" => ">=", "\\union" => "\\cup", "\\intersect" => "\\cap",
                 "\\circ" => "\\o", "\\times" => "\\X", "\\exists" => "\\E", "\\forall" => "\\A" }.freeze
    LEXER = /
      (?<skip>\s+|\\\*[^\n]*) | (?<rule>-{4,}|={4,}) | (?<str>"(?:\\.|[^"\\])*") | (?<num>\d+(?!\w)) |
      (?<id>\w*[A-Za-z]\w*) | (?<sym>\\[A-Za-z]+|#{Regexp.union(SYMBOLS)})
    /x

    INFIX = { "=>" => 1, "<=>" => 2, "~>" => 2, "/\\" => 3, "\\/" => 3, "=" => 5, "#" => 5, "<" => 5, ">" => 5,
              "<=" => 5, ">=" => 5, "\\in" => 5, "\\notin" => 5, "\\subseteq" => 5, "@@" => 6, ":>" => 7, "\\" => 8,
              "\\cup" => 8, "\\cap" => 8, ".." => 9, "+" => 10, "%" => 10, "\\X" => 10, "-" => 11, "*" => 13,
              "\\div" => 13, "\\o" => 13, "^" => 14 }.freeze
    PREFIX = { "~" => 4, "[]" => 4, "<>" => 4, "UNCHANGED" => 4, "ENABLED" => 4, "SUBSET" => 8, "UNION" => 8,
               "DOMAIN" => 9, "-" => 12 }.freeze

    def self.parse(source) = new(source).parse

    def initialize(source)
      @tokens = lex(source)
      @pos = 0
      @bound = 0
    end

    def parse
      expect_rule
      expect("MODULE")
      spec = Spec.new(ident, [], [], {})
      expect_rule
      unit(spec) until peek.type == :end || peek.text.start_with?("====")
      spec
    end

    private

    def lex(source)
      # Comments become blanks so that columns, which junction lists depend on, stay the same.
      source = source.gsub(/\(\*.*?\*\)/m) { |c| c.gsub(/[^\n]/, " ") }
      tokens = []
      line = 1
      line_start = pos = 0
      while pos < source.size
        m = LEXER.match(source, pos)
        raise SyntaxError, "line #{line}: unexpected #{source[pos].inspect}" unless m && m.begin(0) == pos

        type = %i[skip rule str num id sym].find { |t| m[t] }
        text = m[0]
        unless type == :skip
          type = :key if type == :id && KEYWORDS.include?(text)
          tokens << Token.new(type, SYNONYMS.fetch(text, text), line, pos - line_start + 1)
          break if type == :rule && text.start_with?("=")
        end
        pos = m.end(0)
        next unless text.include?("\n")

        line += text.count("\n")
        line_start = source.rindex("\n", pos - 1) + 1
      end
      tokens
    end

    def peek(ahead = 0)
      token = @tokens[@pos + ahead]
      token && token.col > @bound ? token : END_TOKEN
    end

    def advance = peek.tap { @pos += 1 }
    def at?(text) = peek.text == text && peek.type != :str
    def accept(text) = at?(text) && advance

    def expect(text)
      accept(text) || fail!("expected #{text}")
    end

    def fail!(message)
      token = @tokens[@pos] || @tokens.last
      raise SyntaxError, "line #{token&.line}: #{message}, found #{token&.text}"
    end

    def expect_rule = peek.type == :rule ? advance : fail!("expected ----")
    def ident = peek.type == :id ? advance.text : fail!("expected a name")

    def list
      items = [yield]
      items << yield while accept(",")
      items
    end

    def unit(spec)
      if peek.type == :rule then advance
      elsif accept("EXTENDS") then list { ident }
      elsif accept("CONSTANT") || accept("CONSTANTS") then spec.constants.concat(list { ident })
      elsif accept("VARIABLE") || accept("VARIABLES") then spec.variables.concat(list { ident })
      elsif accept("RECURSIVE") then list { ident.tap { params } }
      elsif accept("ASSUME") || accept("THEOREM") then expr
      else
        accept("LOCAL")
        definition.then { |d| spec.defs[d.name] = d }
      end
    end

    def definition
      line = peek.line
      name = ident
      fail!("function definitions are not supported, use a RECURSIVE operator") if at?("[")
      args = params
      expect("==")
      Definition.new(name, args, expr, line)
    end

    # Returns [name, arity] pairs. An operator parameter F(_) has arity 1.
    def params
      return [] unless accept("(")

      list { [accept("_") ? "_" : ident, at?("(") ? params.size : 0] }.tap { expect(")") }
    end

    def expr(min = 0)
      left = prefix
      while (prec = INFIX[peek.text]) && peek.type == :sym && prec >= min
        op = advance.text
        right = expr(op == "=>" ? prec : prec + 1)
        left = op == "\\X" ? [:times, [*(left[0] == :times ? left[1] : [left]), right]] : [:op, op, left, right]
      end
      left
    end

    def prefix
      return junction(peek.text) if at?("/\\") || at?("\\/")
      return postfix(primary) unless (prec = PREFIX[peek.text]) && peek.type != :str

      [:prefix, advance.text, expr(prec)]
    end

    def junction(op)
      column = peek.col
      items = []
      while at?(op) && peek.col == column
        advance
        outer, @bound = @bound, column
        items << expr
        @bound = outer
      end
      items.size == 1 ? items[0] : [op == "/\\" ? :and : :or, items]
    end

    def postfix(node)
      loop do
        if accept("'") then node = [:prime, node]
        elsif accept("[") then node = [:apply, node, tuple_or_one(list { expr }.tap { expect("]") })]
        elsif at?(".") then advance && node = [:apply, node, [:str, ident]]
        else return node
        end
      end
    end

    def tuple_or_one(items) = items.size == 1 ? items[0] : [:tuple, items]

    def primary
      token = peek
      case token.type
      when :num then [:num, advance.text.to_i]
      when :str then [:str, advance.text[1..-2].gsub(/\\(.)/) { { "n" => "\n", "t" => "\t" }.fetch($1, $1) }]
      when :id then name_or_call
      when :key then keyword(advance.text)
      when :sym then symbol(advance.text)
      else fail!("expected an expression")
      end
    end

    def name_or_call
      name = ident
      return [:id, name] unless accept("(")

      [:call, name, list { expr }.tap { expect(")") }]
    end

    def keyword(word)
      case word
      when "TRUE", "FALSE" then [:bool, word == "TRUE"]
      when "IF" then [:if, expr, (expect("THEN"); expr), (expect("ELSE"); expr)]
      when "CASE" then case_arms
      when "LET"
        defs = []
        until accept("IN")
          accept("RECURSIVE") ? list { ident.tap { params } } : defs << definition
        end
        [:let, defs, expr]
      when "CHOOSE"
        name = ident
        expect("\\in")
        [:choose, name, expr, (expect(":"); expr)]
      when "LAMBDA"
        names = list { ident }
        expect(":")
        [:lambda, names, expr]
      else fail!("#{word} is not supported here")
      end
    end

    def case_arms
      arms = []
      loop do
        guard = accept("OTHER") ? [:bool, true] : expr
        expect("->")
        arms << [guard, expr]
        break unless accept("[]")
      end
      [:case, arms]
    end

    def symbol(text)
      case text
      when "(" then expr.tap { expect(")") }
      when "<<" then [:tuple, at?(">>") ? [] : list { expr }].tap { accept(">>_") ? postfix(primary) : expect(">>") }
      when "{" then braces
      when "[" then brackets
      when "@" then [:at]
      when "\\E", "\\A"
        binders = bindings
        expect(":")
        [text == "\\E" ? :exists : :forall, binders, expr]
      else
        @pos -= 1
        fail!("expected an expression")
      end
    end

    # x, y \in S, z \in T
    def bindings
      list { names = list_of_names; expect("\\in"); set = expr; names.map { |n| [n, set] } }.flatten(1)
    end

    def list_of_names
      names = [ident]
      names << ident while accept(",")
      names
    end

    def try
      start = @pos
      yield || (@pos = start) && nil
    end

    def braces
      return [:set, []] if accept("}")

      filter = peek.type == :id && peek(1).text == "\\in" && try do
        name = ident
        advance
        set = expr
        [:filter, name, set, expr] if accept(":")
      end
      return filter.tap { expect("}") } if filter

      first = expr
      return [:image, first, bindings].tap { expect("}") } if accept(":")

      [:set, [first, *(accept(",") ? list { expr } : [])]].tap { expect("}") }
    end

    def brackets
      if peek.type == :id && peek(1).text == "|->" then return fields("|->", :record)
      elsif peek.type == :id && peek(1).text == ":" then return fields(":", :recordset)
      elsif peek.type == :id && ["\\in", ","].include?(peek(1).text)
        binders = bindings
        expect("|->")
        return [:function, binders, expr].tap { expect("]") }
      end

      first = expr
      if accept("->") then [:functionset, first, expr].tap { expect("]") }
      elsif accept("EXCEPT") then [:except, first, list { update }].tap { expect("]") }
      else
        expect("]_")
        [:box, first, postfix(primary)]
      end
    end

    def fields(separator, type)
      [type, list { [ident, (expect(separator); expr)] }].tap { expect("]") }
    end

    def update
      expect("!")
      path = []
      while at?("[") || at?(".")
        path << (accept("[") ? tuple_or_one(list { expr }.tap { expect("]") }) : (advance; [:str, ident]))
      end
      expect("=")
      [path, expr]
    end
  end
end
