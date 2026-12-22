# frozen_string_literal: true

module Tla
  CFG_SECTIONS = %w[SPECIFICATION INIT NEXT INVARIANT INVARIANTS CONSTANT CONSTANTS CHECK_DEADLOCK PROPERTY
                    PROPERTIES SYMMETRY CONSTRAINT CONSTRAINTS ACTION_CONSTRAINT VIEW ALIAS POSTCONDITION].freeze

  # The parts of a TLC .cfg file that this checker uses.
  Config = Struct.new(:init, :next, :invariants, :constants, :deadlock, :skip_stutter, keyword_init: true) do
    def self.parse(text, spec)
      words = text.gsub(/\(\*.*?\*\)/m, " ").gsub(/\\\*.*/, "").scan(/"[^"]*"|<-|[{},=]|[^\s{},=]+/)
      config = new(invariants: [], constants: {}, deadlock: true)
      section = nil
      until words.empty?
        word = words.shift
        if word.match?(/\A[A-Z_]+\z/) && CFG_SECTIONS.include?(word) then section = word
        elsif section == "SPECIFICATION" then config.init, config.next = split(spec, word)
        elsif section == "INIT" then config.init = word
        elsif section == "NEXT" then config.next = word
        elsif section&.start_with?("INVARIANT") then config.invariants << word
        elsif section&.start_with?("CONSTANT")
          raise SyntaxError, "cfg: only `#{word} = value` is supported" unless words.shift == "="

          config.constants[word] = constant(words)
        elsif section == "CHECK_DEADLOCK" then config.deadlock = word == "TRUE"
        else raise SyntaxError, "cfg: #{section || word} is not supported"
        end
      end
      config
    end

    # Finds Init and Next in Spec == Init /\ [][Next]_vars. Fairness does not change safety, so skip it.
    def self.split(spec, name)
      body = spec.defs.fetch(name) { raise SyntaxError, "cfg: #{name} is not defined" }.body
      parts = flatten(body)
      box = parts.find { |p| p[0] == :prefix && p[1] == "[]" && p[2][0] == :box }
      init = parts.find { |p| p[0] == :id }
      raise SyntaxError, "#{name} must have the form Init /\\ [][Next]_vars" unless init && box && box[2][1][0] == :id

      [init[1], box[2][1][1]]
    end

    def self.flatten(node)
      return node[1].flat_map { |n| flatten(n) } if node[0] == :and
      return [*flatten(node[2]), *flatten(node[3])] if node[0, 2] == [:op, "/\\"]

      [node]
    end

    def self.constant(words)
      word = words.shift
      case word
      when "{"
        items = []
        items << constant(words) until words.first == "}" || (words.first == "," && words.shift && false)
        words.shift
        Set.new(items)
      when /\A-?\d+\z/ then word.to_i
      when /\A"/ then word[1..-2]
      when "TRUE", "FALSE" then word == "TRUE"
      else ModelValue.new(word)
      end
    end
  end
  Step = Struct.new(:label, :state)
  # status is :ok, :invariant, :deadlock, :error or :limit.
  # `failures` has the trace to each broken invariant. `complete` is true if the search saw all states.
  # `fired` counts the steps of each action. For :error, `during` is the invariant name or the [action, arguments] that failed.
  Result = Struct.new(:status, :detail, :during, :trace, :generated, :distinct, :depth, :fired, :failures, :complete, keyword_init: true)

  # Breadth-first search, so the trace to a violation is as short as possible.
  class Checker
    DEFAULT_LIMIT = 1_000_000

    # With `all`, the search continues after a broken invariant, to find the other ones.
    def initialize(spec, config, limit: DEFAULT_LIMIT, all: false)
      missing = spec.constants - config.constants.keys
      raise SyntaxError, "no value for constant #{missing.join(', ')}" unless missing.empty?

      @compiler = compiler = Compiler.new(spec, config.constants)
      @initial = compiler.initial(config.init)
      @successors = compiler.successors(config.next)
      @invariants = config.invariants.to_h { |name| [name, compiler.predicate(name)] }
      @deadlock = config.deadlock
      @skip_stutter = config.skip_stutter
      @limit = limit
      @all = all
    end

    def run
      @origin = {} # state => [previous state, label]
      @depth = {}
      @generated = 0
      @fired = Hash.new(0)
      @failures = {}
      @queue = []
      catch(:stop) { search || result(@failures.empty? ? :ok : :invariant, *@failures.first, complete: true) }
    end

    private

    def search
      guard(nil) { @initial.call { |state| visit(state, nil, nil) } }
      head = 0
      while head < @queue.size
        state = @queue[head]
        @queue[head] = nil
        head += 1
        moves = 0
        guard(state) do
          @successors.call(state) do |following, label|
            next if @skip_stutter && following == state

            moves += 1
            @fired[label&.first] += 1
            visit(following, state, label)
          end
        end
        stop(:deadlock, nil, state) if moves.zero? && @deadlock
      end
    end

    def visit(state, from, label)
      @generated += 1
      return if @origin.key?(state)

      @origin[state] = [from, label]
      @depth[state] = from ? @depth[from] + 1 : 1
      @invariants.each do |name, test|
        next if @failures.key?(name)

        guard(state, name) { @failures[name] = state unless test.call(state) }
      end
      stop(:invariant, *@failures.first) if @failures.any? && (!@all || @failures.size == @invariants.size)
      stop(:limit, @limit, nil) if @origin.size >= @limit
      @queue << state
    end

    def guard(state, during = nil)
      yield
    rescue EvalError => e
      stop(:error, e.message, state, during || @compiler.label)
    rescue SystemStackError
      stop(:error, "a loop or a recursion does not end", state, during || @compiler.label)
    end

    def stop(status, detail, state, during = nil) = throw(:stop, result(status, detail, state, during))

    def result(status, detail = nil, state = nil, during = nil, complete: false)
      Result.new(status: status, detail: detail, during: during, trace: trace(state), generated: @generated,
                 distinct: @origin.size, depth: @depth.values.max || 0, fired: @fired,
                 failures: @failures.transform_values { |s| trace(s) }, complete: complete)
    end

    def trace(state)
      steps = []
      while state
        from, label = @origin[state]
        steps.unshift(Step.new(label, state))
        state = from
      end
      steps
    end
  end
end
