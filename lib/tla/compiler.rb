# frozen_string_literal: true

module Tla
  # Compiles a parsed module to Ruby methods. For each TLA+ operator F it can make:
  #   op_F   the value of F
  #   act_F  one block call for each next state that F allows
  #   ini_F  one block call for each initial state that F allows
  # `s` is the current state and `t` is the next state, both arrays in VARIABLES order.
  class Compiler
    Unsupported = Class.new(StandardError)

    COMPARE = %w[< > <= >=].freeze
    BUILTINS = {
      "Len" => "len(%s)", "Head" => "head(%s)", "Tail" => "tail(%s)", "Append" => "(seq(%s) + [%s])",
      "SubSeq" => "subseq(%s, %s, %s)", "Cardinality" => "set(%s).size", "Assert" => "assert(%s, %s)",
      "IsFiniteSet" => "%s.is_a?(Set)", "Print" => "%2$s", "PrintT" => "(%s; true)"
    }.freeze
    NAMES = { "Nat" => "NAT", "Int" => "INT", "STRING" => "STRING", "BOOLEAN" => "BOOLEAN" }.freeze

    def initialize(spec, constants = {})
      @spec = spec
      @vars = spec.variables.each_with_index.to_h
      @constants = constants
      @machine = Object.new.extend(Runtime)
      @machine.singleton_class.include(Runtime)
      @machine.instance_variable_set(:@const, constants)
      @machine.instance_variable_set(:@memo, {})
      @done = {}
      @queue = []
      @scope = {}
      @fresh = 0
      @levels = {}
    end

    # ->(state) { value }
    def predicate(name) = entry("t = nil; truth(#{call_op(name, [], 's')})", "|s|")

    # ->(&block) calls the block with each initial state.
    def initial(name)
      entry("t = nil; s = Array.new(#{@vars.size}, UNSET); #{mode(:ini) { gen([:id, name], 'k.(full(s))') }}", "|&k|")
    end

    # ->(state, &block) calls the block with each next state and its [operator, arguments] label.
    def successors(name)
      body = mode(:act) { gen(@spec.defs.fetch(name) { raise Unsupported, "#{name} is not defined" }.body, "k.(full(t), @label)") }
      entry("@label = nil; t = Array.new(#{@vars.size}, UNSET); #{body}", "|s, &k|")
    end

    # The step that runs now, or that ran when an error stopped the check.
    def label = @machine.instance_variable_get(:@label)

    private

    def entry(body, params)
      code = "lambda { #{params} #{body} }"
      flush
      # The generated code uses private helpers of the machine, so it runs inside it.
      @machine.instance_eval(code)
    end

    def flush
      until @queue.empty?
        kind, name = @queue.shift
        d = @spec.defs.fetch(name)
        @scope = d.params.to_h { |p, arity| [p, arity.zero? ? :value : :op] }
        args = d.params.map { |p, _| "v_#{p}" }
        code =
          if kind == "op"
            body = value(d.body, "s")
            # A constant operator has one value, so keep it.
            body = "@memo.fetch(#{name.inspect}) { |n| @memo[n] = #{body} }" if d.params.empty? && level(d.body) == 0
            "def op_#{name}(#{['s', 't', *args].join(', ')}) = (#{body})"
          else
            "def #{kind}_#{name}(#{['s', 't', *args].join(', ')}, &k)\n#{mode(kind.to_sym) { gen(d.body, 'k.()') }}\nend"
          end
        @scope = {}
        @machine.instance_eval(code)
      end
    end

    def need(kind, name)
      @queue << [kind, name] unless @done[[kind, name]]
      @done[[kind, name]] = true
      "#{kind}_#{name}"
    end

    def mode(kind)
      old, @mode = @mode, kind
      yield
    ensure
      @mode = old
    end

    def scoped(names)
      old = @scope
      @scope = old.merge(names)
      yield
    ensure
      @scope = old
    end

    # 0 constant, 1 reads variables, 2 has primes.
    def level(node)
      return 0 unless node.is_a?(Array)
      return [2, node.drop(1).map { |n| level(n) }.max || 0].max if node[0] == :prime
      return 2 if node[0] == :prefix && node[1] == "UNCHANGED"

      own = %i[id call].include?(node[0]) ? name_level(node[1]) : 0
      rest = node.map { |n| n.is_a?(Definition) ? level(n.body) : level(n) }
      [own, *rest].max
    end

    def name_level(name)
      return 1 if @vars.key?(name)
      return 0 unless (d = @spec.defs[name]) && !@scope.key?(name)

      @levels.fetch(name) do
        @levels[name] = 0
        @levels[name] = level(d.body)
      end
    end

    def temp = "k#{@fresh += 1}"

    # Code for the value of an expression in the state held by the Ruby variable `st`.
    def value(node, st)
      sub = ->(n) { value(n, st) }
      case node[0]
      when :num, :bool then node[1].to_s
      when :str then node[1].inspect
      when :at then "at"
      when :id then name_value(node[1], st)
      when :call then call_value(node[1], node[2], st)
      when :prime then value(node[1], "t").then { |c| c.start_with?("op_") ? "(full(t); #{c})" : c }
      when :op then op(node[1], node[2], node[3], st)
      when :prefix then prefix(node[1], node[2], st)
      when :and then "(#{node[1].map { |n| bool(n, st) }.join(' && ')})"
      when :or then "(#{node[1].map { |n| bool(n, st) }.join(' || ')})"
      when :if then "(#{bool(node[1], st)} ? #{sub.(node[2])} : #{sub.(node[3])})"
      when :case
        arms = node[1].map { |g, e| "#{bool(g, st)} ? #{sub.(e)} : " }.join
        "(#{arms}raise(EvalError, 'no CASE arm is true'))"
      when :let then "(#{let(node[1], st) { sub.(node[2]) }})"
      when :tuple then "[#{node[1].map(&sub).join(', ')}]"
      when :set then "Set[#{node[1].map(&sub).join(', ')}]"
      when :times then "product([#{node[1].map(&sub).join(', ')}])"
      when :apply then "apply(#{sub.(node[1])}, #{sub.(node[2])})"
      when :record then "{#{node[1].map { |k, e| "#{k.inspect} => #{sub.(e)}" }.join(', ')}}"
      when :recordset then "records({#{node[1].map { |k, e| "#{k.inspect} => #{sub.(e)}" }.join(', ')}})"
      when :functionset then "functions(#{sub.(node[1])}, #{sub.(node[2])})"
      when :except
        node[2].reduce(sub.(node[1])) do |f, (path, e)|
          "except(#{f}, [#{path.map(&sub).join(', ')}]) { |at| #{sub.(e)} }"
        end.then { |c| "(#{c})" }
      when :exists then quantifier(node, "any?", st)
      when :forall then quantifier(node, "all?", st)
      when :choose then bind(node[1], node[2], "choose(%s)", st) { bool(node[3], st) }
      when :filter then "Set.new(#{bind(node[1], node[2], '%s.select', st) { bool(node[3], st) }})"
      when :image then collect(node[2], node[1], st, "Set.new(%s)") { |_, body| body }
      when :function then collect(node[1], node[2], st, "function(%s.to_h)") { |key, body| "[#{key}, #{body}]" }
      else raise Unsupported, "#{node[0]} is not supported"
      end
    end

    def bool(node, st)
      code = value(node, st)
      known = %i[bool and or exists forall].include?(node[0]) ||
              (node[0] == :op && INFIX_BOOLEAN.include?(node[1])) || (node[0] == :prefix && node[1] == "~")
      known ? code : "truth(#{code})"
    end
    INFIX_BOOLEAN = %w[= # < > <= >= \\in \\notin \\subseteq => <=> /\\ \\/].freeze

    def name_value(name, st)
      case @scope[name]
      when :value, :op then "v_#{name}"
      when :lazy then "v_#{name}.()"
      else
        if @vars.key?(name) then st == "t" || @mode == :ini ? "read(#{st}, #{@vars[name]})" : "#{st}[#{@vars[name]}]"
        elsif @constants.key?(name) then "@const[#{name.inspect}]"
        elsif NAMES.key?(name) then NAMES[name]
        else call_op(name, [], st)
        end
      end
    end

    def call_value(name, args, st)
      return "v_#{name}.(#{args.map { |a| value(a, st) }.join(', ')})" if @scope[name]
      return "seq(#{value(args[0], st)}).select(&#{function_arg(args[1], st)})" if name == "SelectSeq"
      return format(BUILTINS[name], *args.map { |a| value(a, st) }) if BUILTINS.key?(name) && !@spec.defs.key?(name)

      call_op(name, args, st)
    end

    def call_op(name, args, st) = "#{need('op', name)}(#{[st, st == 't' ? 'nil' : 't', *arguments(name, args, st)].join(', ')})"

    def arguments(name, args, st)
      d = @spec.defs[name] or raise Unsupported, "#{name} is not defined"
      raise Unsupported, "#{name} takes #{d.params.size} arguments, not #{args.size}" if d.params.size != args.size

      args.zip(d.params).map { |a, (_, arity)| arity.zero? ? value(a, st) : function_arg(a, st) }
    end

    def function_arg(node, st)
      if node[0] == :lambda
        scoped(node[1].to_h { |n| [n, :value] }) { "->(#{node[1].map { |n| "v_#{n}" }.join(', ')}) { #{value(node[2], st)} }" }
      elsif @scope[node[1]] == :op then "v_#{node[1]}"
      else
        d = @spec.defs[node[1]] or raise Unsupported, "#{node[1]} is not an operator"
        names = d.params.map { |p, _| [:id, p] }
        function_arg([:lambda, d.params.map(&:first), [:call, node[1], names]], st)
      end
    end

    def op(name, a, b, st)
      return membership(value(a, st), b, st) if name == "\\in"
      return "!#{membership(value(a, st), b, st)}" if name == "\\notin"

      if (joiner = { "/\\" => "&&", "\\/" => "||" }[name]) then return "(#{bool(a, st)} #{joiner} #{bool(b, st)})" end
      return "(!#{bool(a, st)} || #{bool(b, st)})" if name == "=>"
      return "(#{bool(a, st)} == #{bool(b, st)})" if name == "<=>"

      x = value(a, st)
      y = value(b, st)
      case name
      when "=" then "(#{x} == #{y})"
      when "#" then "(#{x} != #{y})"
      when *COMPARE, "+", "-", "*" then "(int(#{x}) #{name} int(#{y}))"
      when "^" then "(int(#{x})**int(#{y}))"
      when "\\div" then "div(#{x}, #{y})"
      when "%" then "mod(#{x}, #{y})"
      when ".." then "range(#{x}, #{y})"
      when "\\cup" then "(set(#{x}) | set(#{y}))"
      when "\\cap" then "(set(#{x}) & set(#{y}))"
      when "\\" then "(set(#{x}) - set(#{y}))"
      when "\\subseteq" then "(set(#{x}) <= set(#{y}))"
      when "\\o" then "concat(#{x}, #{y})"
      when "@@" then "merge(#{x}, #{y})"
      when ":>" then "function({ #{x} => #{y} })"
      else raise Unsupported, "operator #{name} is not supported"
      end
    end

    # Tests membership without listing the set, because the set can be infinite, as in f \in [S -> Nat].
    def membership(item, set, st)
      v = temp
      test =
        case set[0]
        when :functionset
          "(#{v}.is_a?(Array) || #{v}.is_a?(Hash)) && domain(#{v}) == #{value(set[1], st)} && " \
          "pairs(#{v}).each_value.all? { |e| #{membership('e', set[2], st)} }"
        when :recordset
          keys = "#{v}.is_a?(Hash) && #{v}.keys.to_set == Set#{set[1].map(&:first).inspect}"
          [keys, *set[1].map { |k, s| membership("#{v}[#{k.inspect}]", s, st) }].join(" && ")
        when :prefix
          "#{v}.is_a?(Set) && #{v}.all? { |e| #{membership('e', set[2], st)} }" if set[1] == "SUBSET"
        when :call
          "#{v}.is_a?(Array) && #{v}.all? { |e| #{membership('e', set[2][0], st)} }" if set[1] == "Seq"
        when :op
          "(#{membership(v, set[2], st)} || #{membership(v, set[3], st)})" if set[1] == "\\cup"
        end
      test ? "(#{v} = #{item}; #{test})" : "member?(#{item}, #{value(set, st)})"
    end

    def prefix(name, node, st)
      case name
      when "~" then "!#{bool(node, st)}"
      when "-" then "(-int(#{value(node, st)}))"
      when "DOMAIN" then "domain(#{value(node, st)})"
      when "SUBSET" then "subsets(#{value(node, st)})"
      when "UNION" then "set(#{value(node, st)}).reduce(Set[]) { |a, b| a | set(b) }"
      when "UNCHANGED" then "(#{value([:prime, node], st)} == #{value(node, st)})"
      else raise Unsupported, "#{name} is not supported"
      end
    end

    def bind(name, set, code, st)
      list = "set(#{value(set, st)})"
      scoped(name => :value) { "#{format(code, list)} { |v_#{name}| #{yield} }" }
    end

    def quantifier(node, method, st)
      nest = lambda do |binders|
        next bool(node[2], st) if binders.empty?

        (name, set), *rest = binders
        bind(name, set, "%s.#{method}", st) { nest.(rest) }
      end
      nest.(node[1])
    end

    def collect(binders, body, st, wrap)
      names = binders.map(&:first)
      key = names.size == 1 ? "v_#{names[0]}" : "[#{names.map { |n| "v_#{n}" }.join(', ')}]"
      nest = lambda do |rest|
        next "[#{yield(key, value(body, st))}]" if rest.empty?

        bind(rest[0][0], rest[0][1], "%s.flat_map", st) { nest.(rest.drop(1)) }
      end
      format(wrap.gsub("%s", "%<list>s"), list: nest.(binders))
    end

    # LET values are lazy, because a branch that needs none of them must not fail.
    def let(defs, st)
      return yield if defs.empty?

      d, *rest = defs
      code =
        if d.params.empty?
          body = value(d.body, st)
          level(d.body) == 2 ? "-> { #{body} }" : "lazy { #{body} }"
        else
          scoped(d.params.to_h { |p, _| [p, :value] }.merge(d.name => :op)) do
            "->(#{d.params.map { |p, _| "v_#{p}" }.join(', ')}) { #{value(d.body, st)} }"
          end
        end
      scoped(d.name => d.params.empty? ? :lazy : :op) { "v_#{d.name} = #{code}\n#{let(rest, st) { yield }}" }
    end

    # Code that runs `k` once for each way to make the formula true.
    def gen(node, k)
      case node[0]
      when :and then node[1].reverse.reduce(k) { |rest, n| gen(n, rest) }
      when :or then branches(k) { |k1| node[1].map { |n| gen(n, k1) }.join("\n") }
      when :if then branches(k) { |k1| "if #{bool(node[1], 's')}\n#{gen(node[2], k1)}\nelse\n#{gen(node[3], k1)}\nend" }
      when :let then let(node[1], "s") { gen(node[2], k) }
      when :exists
        branches(k) { |k1| exists(node[1], node[2], k1) }
      when :op then gen_op(node, k)
      when :prefix then node[1] == "UNCHANGED" && @mode == :act ? unchanged(node[2], k) : guard(node, k)
      when :id, :call then gen_call(node[1], node[2] || [], k) || guard(node, k)
      else guard(node, k)
      end
    end

    def guard(node, k) = "if #{bool(node, 's')}\n#{k}\nend"

    def branches(k)
      return yield(k) if k.match?(/\Ak\d*\.\(\)\z/)

      name = temp
      "#{name} = -> {\n#{k}\n}\n#{yield("#{name}.()")}"
    end

    def exists(binders, body, k)
      return gen(body, k) if binders.empty?

      (name, set), *rest = binders
      bind(name, set, "%s.each", "s") { "\n#{exists(rest, body, k)}\n" }
    end

    def gen_op(node, k)
      _, name, a, b = node
      return gen([:and, [a, b]], k) if name == "/\\"
      return gen([:or, [a, b]], k) if name == "\\/"

      target = target_index(a)
      if target && name == "=" then assign(target, value(b, "s"), k)
      elsif target && name == "\\in"
        item = temp
        "set(#{value(b, 's')}).each { |#{item}|\n#{assign(target, item, k)}\n}"
      else guard(node, k)
      end
    end

    def target_index(node)
      if @mode == :act
        return unless node[0] == :prime

        node = node[1]
      end
      @vars[node[1]] if node[0] == :id && !@scope.key?(node[1])
    end

    def assign(index, code, k)
      st = @mode == :act ? "t" : "s"
      v = temp
      branches(k) do |k1|
        "#{v} = #{code}\nif #{st}[#{index}].equal?(UNSET)\n#{st}[#{index}] = #{v}\n#{k1}\n#{st}[#{index}] = UNSET\n" \
        "elsif #{st}[#{index}] == #{v}\n#{k1}\nend"
      end
    end

    def unchanged(node, k)
      node = @spec.defs[node[1]].body if node[0] == :id && @spec.defs.key?(node[1])
      items = node[0] == :tuple ? node[1] : [node]
      items.reverse.reduce(k) { |rest, n| gen([:op, "=", [:prime, n], n], rest) }
    end

    def gen_call(name, args, k)
      return if @scope.key?(name) || !@spec.defs.key?(name) || name_level(name) < (@mode == :act ? 2 : 1)

      call = arguments(name, args, "s")
      return "#{need('ini', name)}(#{['s', 'nil', *call].join(', ')}) {\n#{k}\n}" if @mode == :ini

      old = temp
      "#{old} = @label\n@label ||= [#{name.inspect}, [#{call.join(', ')}]]\n" \
      "#{need('act', name)}(#{['s', 't', *call].join(', ')}) {\n#{k}\n}\n@label = #{old}"
    end
  end

  module Runtime
    module_function

    def read(state, index)
      state[index].tap { |v| raise EvalError, "a variable is read before it has a value" if v.equal?(UNSET) }
    end

    def full(state)
      raise EvalError, "the step gives no value to a variable" if state.any? { |v| v.equal?(UNSET) }

      state.dup
    end

    def lazy
      done = value = nil
      -> { done ? value : (value = yield).tap { done = true } }
    end
  end
end
