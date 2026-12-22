# frozen_string_literal: true

module Tla
  # Ruby method calls, by the static type of the receiver.
  module Methods
    # TLA+ operators for Ruby behavior that TLA+ does not have. Only those in use go in the output.
    HELPERS = {
      "Forced" => "Forced(x) == x = x",
      "Get" => 'Get(h, k) == IF k \in DOMAIN h THEN h[k] ELSE NIL',
      "At" => "At(s, i) == IF i >= 0 /\\ i < Len(s) THEN s[i + 1]\n" \
              "            ELSE IF i < 0 /\\ -i <= Len(s) THEN s[Len(s) + i + 1] ELSE NIL",
      "Put" => "Put(h, k, v) == (k :> v) @@ h",
      "SetAt" => "SetAt(s, i, v) == IF i >= Len(s)\n" \
                 "                  THEN [j \\in 1..(i + 1) |-> IF j <= Len(s) THEN s[j] ELSE IF j = i + 1 THEN v ELSE NIL]\n" \
                 "                  ELSE IF i >= 0 THEN [s EXCEPT ![i + 1] = v]\n" \
                 "                  ELSE IF i < 0 /\\ -i <= Len(s) THEN [s EXCEPT ![Len(s) + i + 1] = v]\n" \
                 '                  ELSE Assert(FALSE, "an array index is out of range")',
      "Keep" => 'Keep(h, D) == [key \in D |-> h[key]]',
      "Range" => 'Range(f) == {f[i] : i \in DOMAIN f}',
      "Reverse" => 'Reverse(s) == [i \in DOMAIN s |-> s[Len(s) - i + 1]]',
      "MinOf" => 'MinOf(S) == IF S = {} THEN NIL ELSE CHOOSE x \in S : \A y \in S : x <= y',
      "MaxOf" => 'MaxOf(S) == IF S = {} THEN NIL ELSE CHOOSE x \in S : \A y \in S : x >= y',
      "FirstAt" => 'FirstAt(s, I) == IF I = {} THEN NIL ELSE s[MinOf(I)]',
      "SumOver" => "RECURSIVE SumOver(_, _)\nSumOver(f, D) == IF D = {} THEN 0\n" \
                   "                 ELSE LET i == CHOOSE i \\in D : TRUE IN f[i] + SumOver(f, D \\ {i})",
      "Sum" => "Sum(f) == SumOver(f, DOMAIN f)"
    }.freeze

    COMPARE = { :< => "<", :> => ">", :<= => "<=", :>= => ">=" }.freeze
    ARITHMETIC = { :+ => "+", :- => "-", :* => "*", :/ => "\\div", :% => "%", :modulo => "%", :div => "\\div", :** => "^" }.freeze
    SAME = %i[freeze dup clone itself to_a to_h to_set entries].freeze
    OUTPUT = %i[puts p print pp warn sleep].freeze
    SELECT = { select: true, filter: true, reject: false, select!: true, filter!: true, keep_if: true, reject!: false, delete_if: false }.freeze
    MUTATORS = (%i[<< push append unshift prepend add concat merge! update store delete shift pop clear replace map! collect!] +
                SELECT.keys.grep(/!|_if/)).freeze

    # A helper can use another helper, so repeat until no new one appears.
    def self.helper_text(body)
      found = []
      loop do
        more = HELPERS.keys.select { |n| [body, *HELPERS.values_at(*found)].any? { |t| t.match?(/\b#{n}\(/) } }
        break if more == found

        found = more
      end
      HELPERS.values_at(*found).join("\n")
    end

    private

    def int(text) = Val.of(text, Types::INT)

    def call(node, env, &k)
      name = node.name
      receiver = node.receiver
      args = node.arguments&.arguments || []
      return own_call(node, args, env, &k) if receiver.nil? || receiver.is_a?(Prism::SelfNode)
      return constant_call(node, args, env, &k) if receiver.is_a?(Prism::ConstantReadNode) && !@const_vals.key?(receiver.name)
      return condition(receiver, env) { |c, e| k.(bool(negate(c)), e) } if name == :!
      return each(node, args, env, &k) if %i[each times each_with_index upto].include?(name)
      return set_item(node, args, env, &k) if name == :[]=
      return mutate(node, args, env, &k) if MUTATORS.include?(name)

      ev_all([receiver, *args], env) do |(object, *values), e|
        next checked(object, name, values, node, e) { |o, vals| k.(send_to(o, name, vals, node, e), e) } unless node.safe_navigation? && object.type.opt

        let(:object, object) do |o|
          solid = o.with(type: o.type.solid)
          branch(node, e, k) do |e2, k2|
            choose("#{Text.p(o.text)} = NIL", k2.(nil_val, e2), checked(solid, name, values, node, e2) { |s, vals| k2.(send_to(s, name, vals, node, e2), e2) })
          end
        end
      end
    end

    def own_call(node, args, env, &k)
      name = node.name
      if (method = @source.methods[name]) then inline(method, node, args, env, &k)
      elsif @source.readers.include?(name) && args.empty?
        fail!("@#{name} has no value", node) unless env.ivars.key?(name)
        k.(read_ivar(name, env), env)
      elsif OUTPUT.include?(name)
        ev_all(args, env) do |vals, e|
          vals.reverse.reduce(-> { k.(nil_val, e) }) { |rest, v| Text.risky?(v.text) ? -> { force(v, &rest) } : rest }.call
        end
      elsif name == :raise
        raise_exception(node, args, env)
      elsif name == :loop then endless_loop(node, env, &k)
      else fail!("method `#{name}` is not defined in this file", node)
      end
    end

    # Puts the body of a helper method in the place of the call.
    def inline(method, node, args, env, &k)
      fail!("a call with a block is not supported here", node) if node.block
      fail!("`#{method.name}` calls itself, and recursion is not supported", node) if env.stack.include?(method.name)

      keywords = args.last.is_a?(Prism::KeywordHashNode) ? args.last.elements.to_h { |a| [a.key.unescaped.to_sym, a.value] } : {}
      positional = keywords.empty? ? args : args[0...-1]
      fail!("* is not supported in a call", node) if positional.any?(Prism::SplatNode)
      names, defaults = helper_parameters(method, positional, keywords, node)
      ev_all([*positional, *keywords.values], env) do |vals, e|
        given = names.zip(vals).to_h
        back = ->(e2) { e2.with(locals: e.locals, jumps: e.jumps, stack: e.stack, rescues: e.rescues) }
        finish = ->(v, e2) { k.(v, back.(e2)) }
        inner = e.with(locals: {}, jumps: { ret: finish, rse: ->(v, e2) { e.jumps[:rse].(v, back.(e2)) } }, stack: [*e.stack, method.name])
        bind = lambda do |rest, e2|
          next ev(method.node.body, e2, &finish) if rest.empty?

          (name, val), *others = rest
          let(name, val) { |v| bind.(others, e2.local(name, v)) }
        end
        with_defaults(defaults, inner) { |more, e2| bind.([*given, *more], e2) }
      end
    end

    def helper_parameters(method, positional, keywords, node)
      parameters = method.node.parameters
      return [[], []] if parameters.nil? && positional.empty? && keywords.empty?

      fail!("wrong number of arguments for `#{method.name}`", node) unless parameters
      if [parameters.rest, parameters.keyword_rest, parameters.block, *parameters.posts].any?
        fail!("`#{method.name}` has a parameter form that is not supported", node)
      end
      required = parameters.requireds.size
      all = [*parameters.requireds, *parameters.optionals]
      unless positional.size.between?(required, all.size) && (keywords.keys - parameters.keywords.map(&:name)).empty?
        fail!("wrong number of arguments for `#{method.name}`", node)
      end
      missing = all.drop(positional.size) + parameters.keywords.reject { |p| keywords.key?(p.name) }
      fail!("missing keyword for `#{method.name}`", node) if missing.any?(Prism::RequiredKeywordParameterNode)
      [all.take(positional.size).map(&:name) + keywords.keys, missing]
    end

    def with_defaults(defaults, env, &block)
      ev_all(defaults.map(&:value), env) { |vals, e| block.(defaults.map(&:name).zip(vals), e) }
    end

    def constant_call(node, args, env, &k)
      ev_all(args, env) do |vals, e|
        val =
          case [node.receiver.name, node.name, vals.size]
          in [:Set, :[], _] then set_of(vals, node)
          in [:Set, :new, 0] then Val.of("{}", Types.set(Types::NONE))
          in [:Set, :new, 1] then to_set(vals[0], node)
          in [:Array, :new, 0] then Val.of("<<>>", Types.seq(Types::NONE))
          in [:Array, :new, 2] unless vals[1].type.collection?
            Val.of("[i \\in 1..#{Text.p(vals[0].text)} |-> #{vals[1].text}]", Types.seq(vals[1].type))
          in [:Hash, :new, 0] then Val.of("<<>>", Types.hash(Types::NONE, Types::NONE))
          in [:Hash, :new, 1] if !node.block && !vals[0].type.collection? && Text.atomic?(vals[0].text)
            Val.of("<<>>", Types.hash(Types::NONE, vals[0].type, vals[0].text))
          else fail!("`#{node.receiver.name}.#{node.name}` is not supported in this form", node)
          end
        k.(val, e)
      end
    end

    def set_of(vals, node)
      vals.each { |v| owned!(v, node) }
      Val.of("{#{vals.map(&:text).join(', ')}}", Types.set(vals.map(&:type).reduce(Types::NONE, :|)))
    end

    # A short list that is known now becomes one copy of the block for each item. The copies of an `if` in the
    # block multiply, so a longer list becomes a loop.
    def each(node, args, env, &k)
      fail!("each needs a block", node) unless node.block.is_a?(Prism::BlockNode) && args.size == (node.name == :upto ? 1 : 0)
      items = known_items(node)
      return each_in_list(node, args, env, &k) unless items && items.size <= 3

      outer = env
      names = block_names(node.block)
      restore = lambda do |e|
        e.with(jumps: outer.jumps, rescues: outer.rescues, locals: e.locals.slice(*outer.locals.keys).merge(outer.locals.slice(*names)))
      end
      finish = ->(e, v = no_result(node.name)) { k.(v, restore.(e)) }
      run = lambda do |i, e|
        next finish.(e) if i == items.size

        following = lambda do |v, e2|
          Text.risky?(v.text) ? force(v) { run.(i + 1, restore.(e2)) } : run.(i + 1, restore.(e2))
        end
        inner = e.with(jumps: outer.jumps.merge(nxt: following, brk: ->(v, e2) { finish.(e2, v) },
                                                 rse: ->(v, e2) { outer.jumps[:rse].(v, restore.(e2)) }))
        ev(items[i], inner) do |v, e2|
          values = spread_items(names, node.name == :each_with_index ? [v, int(i.to_s)] : [v], node)
          e3 = names.zip(values).reduce(e2) { |acc, (n, val)| n ? acc.local(n, val || nil_val) : acc }
          ev(node.block.body, e3, &following)
        end
      end
      run.(0, env)
    end

    def known_items(node)
      list = strip(node.receiver)
      list = strip(@source.constants[list.name]) if list.is_a?(Prism::ConstantReadNode) && @source.constants.key?(list.name)
      return if node.name == :upto

      if node.name == :times
        return unless list.is_a?(Prism::IntegerNode)

        return (0...list.value).map { |i| number(i) }
      end
      return list.elements if list.is_a?(Prism::ArrayNode)

      ends = list.is_a?(Prism::RangeNode) ? [strip(list.left), strip(list.right)] : []
      return unless ends.size == 2 && ends.all?(Prism::IntegerNode)

      Range.new(*ends.map(&:value), list.exclude_end?).map { |i| number(i) }
    end

    def number(value) = Prism.parse(value.to_s).value.statements.body[0]

    def strip(node)
      node = node.body.body[0] while node.is_a?(Prism::ParenthesesNode)
      node.is_a?(Prism::CallNode) && %i[freeze to_a].include?(node.name) ? strip(node.receiver) : node
    end

    def block_names(block)
      case block.parameters
      when nil then []
      when Prism::NumberedParametersNode then (1..block.parameters.maximum).map { |i| :"_#{i}" }
      when Prism::ItParametersNode then [:it]
      else
        params = block.parameters.parameters
        unless params.requireds.all?(Prism::RequiredParameterNode) && params.compact_child_nodes.size == params.requireds.size
          fail!("this form of block parameter is not supported", block)
        end
        params.requireds.map(&:name)
      end
    end

    # The value of the block for the given items.
    def yield_to(node, items, env)
      block = node.block or fail!("`#{node.name}` needs a block", node)
      if block.is_a?(Prism::BlockArgumentNode)
        symbol = block.expression
        fail!("only &:name is supported", node) unless symbol.is_a?(Prism::SymbolNode)
        return send_to(items[0], symbol.unescaped.to_sym, [], node, env)
      end
      names = block_names(block)
      items = spread_items(names, items, node)
      if names.size == 1 && items.size == 2
        items = [Val.of("<<#{items.map(&:text).join(', ')}>>", Type.new(:tuple, false, items.map(&:type)))]
      end
      inner = names.zip(items).reduce(env) { |e, (n, v)| e.local(n, v) }
      capture(inner, scoped: true) do |e, finish|
        ev(block.body, e.with(jumps: e.jumps.merge(nxt: finish)), &finish)
      end
    end

    # |a, b| takes the parts of one item.
    def spread_items(names, items, node)
      return items unless names.size > 1 && items.size == 1

      names.each_index.map { |i| index(items[0], int(i.to_s), node) }
    end

    def test_block(node, items, env) = truthy(yield_to(node, items, env))

    def set_item(node, args, env, &k)
      fail!("this form of []= is not supported", node) unless args.size == 2
      pure!(node.receiver, env)
      ev_all(args, env) { |(key, val), e| assign(node, val, e, key: key, &k) }
    end

    def mutate(node, args, env, &k)
      pure!(node.receiver, env)
      ev_all([node.receiver, *args], env) do |(object, *vals), e|
        let(:old, object) do |old|
          changed, result = change(old, node, vals, e)
          changed = risk(changed, object.type.opt)
          assign(node.receiver, changed, e, in_place: true) { |v, e2| k.(result || v, e2) }
        end
      end
    end

    # The new collection, and the result of the call if that is not the collection.
    def change(old, node, vals, env)
      name = node.name
      return [old.with(text: old.type.base == :set ? "{}" : "<<>>", elems: {})] if name == :clear
      return [Val.of("Assert(FALSE, #{Text.quote("nil has no method #{name}")})", Types::NONE)] unless old.type.base
      if SELECT.key?(name)
        # Ruby returns nil from these if nothing changed. The check fails if the program uses that result.
        result = no_result(name) if name.end_with?("!")
        return [select(old, node, env, SELECT[name]), result]
      end

      vals.each { |v| owned!(v, node) } unless %i[concat merge! update delete replace].include?(name)
      elems = vals.reduce(old.elems) { |h, v| h.merge(v.elems) }
      type = old.type.solid
      added = vals.map(&:type)
      s = Text.p(old.text)
      case [type.base == :tuple ? :seq : type.base, name, vals.size]
      in [:seq, :<<, 1] | [:seq, :push | :append, 1]
        [Val.of("Append(#{old.text}, #{vals[0].text})", type | Types.seq(added[0]), {}, elems)]
      in [:seq, :unshift | :prepend, 1] then [Val.of("<<#{vals[0].text}>> \\o #{s}", type | Types.seq(added[0]), {}, elems)]
      in [:seq, :concat, 1] then [Val.of("#{s} \\o #{Text.p(vals[0].text)}", type | added[0].solid, {}, elems)]
      in [:seq, :replace, 1] | [:set, :replace, 1] | [:hash | :rec, :replace, 1] then [vals[0].with(top: {})]
      in [:seq, :shift, 0]
        [Val.of("IF #{s} = <<>> THEN <<>> ELSE Tail(#{old.text})", Types.seq(type.element), {}, old.elems), index(old, int("0"), node)]
      in [:seq, :pop, 0]
        [Val.of("IF #{s} = <<>> THEN <<>> ELSE SubSeq(#{old.text}, 1, Len(#{old.text}) - 1)", Types.seq(type.element), {}, old.elems),
         index(old, int("-1"), node)]
      in [:seq, :delete, 1]
        x = fresh(:x)
        item = "IF #{Text.p(vals[0].text)} \\in Range(#{old.text}) THEN #{vals[0].text} ELSE NIL"
        [Val.of("SelectSeq(#{old.text}, LAMBDA #{x} : #{x} # #{Text.p(vals[0].text)})", type, {}, old.elems), Val.of(item, added[0].nilable)]
      in [:seq, :map! | :collect!, 0] then [map(old, node, env)]
      in [:set, :<< | :add, 1] then [Val.of("#{s} \\cup {#{vals[0].text}}", type | Types.set(added[0]), {}, elems)]
      in [:set, :delete, 1] then [Val.of("#{s} \\ {#{vals[0].text}}", type, {}, old.elems)]
      in [:set, :merge! | :merge | :concat, 1] then [Val.of("#{s} \\cup #{Text.p(to_set(vals[0], node).text)}", type | to_set(vals[0], node).type, {}, elems)]
      in [:hash | :rec, :store, 2] then [put(old, vals[0], vals[1], node), vals[1]]
      in [:hash | :rec, :merge! | :update, 1] then [merge(old, vals[0])]
      in [:hash | :rec, :delete, 1]
        key = Text.p(vals[0].text)
        [Val.of("Keep(#{old.text}, DOMAIN #{s} \\ {#{key}})", as_hash(type), {}, old.elems),
         Val.of("Get(#{old.text}, #{vals[0].text})", type.element.nilable, old.elems, old.elems)]
      else unknown(old, name, node)
      end
    end

    def no_result(name) = Val.of("Assert(FALSE, #{Text.quote("the result of #{name} is not supported")})", Types::NONE)

    def as_hash(type) = type.base == :rec ? Types.hash(type.key, type.element) : type

    def unknown(object, name, node)
      fail!("`#{name}` is not supported on #{object.type.to_s.sub(/\A(?=[AI])/, 'an ').sub(/\A(?!an )/, 'a ')}", node)
    end

    def put(object, key, val, node)
      risk(put_value(object, key, val, node), object.type.opt || (%i[seq tuple].include?(object.type.base) && !key.text.match?(/\A\d+\z/)))
    end

    def put_value(object, key, val, node)
      type = object.type.solid
      elems = object.elems.merge(val.elems)
      case type.base
      when nil then Val.of("Assert(FALSE, #{Text.quote('nil has no method []=')})", Types::NONE)
      when :seq, :tuple
        # A write after the end fills the gap with nil.
        item = %w[0 -1].include?(key.text) ? val.type : val.type.nilable
        Val.of("SetAt(#{object.text}, #{key.text}, #{val.text})", type | Types.seq(item), {}, elems)
      when :rec, :hash
        if known_key?(type, key)
          names = key.type.arg
          fields = type.arg.to_h { |f, t| [f, names == Set[f] ? val.type : (names.include?(f) ? t | val.type : t)] }
          return Val.of("[#{object.text} EXCEPT ![#{key.text}] = #{val.text}]", type.with(arg: fields), {}, elems)
        end
        widened = as_hash(type) | Types.hash(key.type, val.type, as_hash(type).arg[2])
        Val.of("Put(#{object.text}, #{key.text}, #{val.text})", widened, {}, elems)
      else unknown(object, :[]=, node)
      end
    end

    def known_key?(type, key) = type.base == :rec && key.type.base == :sym && !key.type.opt && key.type.arg&.subset?(type.arg.keys.to_set)

    def merge(left, right)
      type = as_hash(left.type.solid) | as_hash(right.type.solid).then { |t| t.with(arg: [t.arg[0], t.arg[1], as_hash(left.type).arg[2]]) }
      same = left.type.base == :rec && right.type.base == :rec && right.type.arg.keys.to_set <= left.type.arg.keys.to_set
      type = left.type.with(arg: left.type.arg.merge(right.type.arg)) if same
      Val.of("#{Text.p(right.text)} @@ #{Text.p(left.text)}", type, {}, left.elems.merge(right.elems))
    end

    def index(object, key, node) = risk(index_value(object, key, node), object.type.opt)

    def index_value(object, key, node)
      type = object.type
      item = ->(text, t) { Val.of(text, t, object.elems, object.elems) }
      case type.base
      when nil then item.("Assert(FALSE, #{Text.quote('nil has no method []')})", Types::NONE)
      when :seq then item.("At(#{object.text}, #{key.text})", type.arg.nilable)
      when :tuple
        i = key.text.match?(/\A-?\d+\z/) ? key.text.to_i : nil
        next_type = i && type.arg[i]
        next_type ? item.("#{Text.p(object.text)}[#{i % type.arg.size + 1}]", next_type) : item.("At(#{object.text}, #{key.text})", type.element.nilable)
      when :rec, :hash
        if known_key?(type, key)
          return item.("#{Text.p(object.text)}[#{key.text}]", type.arg.values_at(*key.type.arg).reduce(:|))
        end
        default = as_hash(type).arg[2]
        if default == "NIL" then item.("Get(#{object.text}, #{key.text})", type.element.nilable)
        else item.("IF #{Text.p(key.text)} \\in DOMAIN #{Text.p(object.text)} THEN #{Text.p(object.text)}[#{key.text}] ELSE #{default}", type.element)
        end
      else unknown(object, :[], node)
      end
    end

    def equal(a, b)
      kinds = [a, b].map { |v| { tuple: :seq, rec: :hash }.fetch(v.type.base, v.type.base) }
      return "TRUE" if a.text == b.text && kinds.uniq.size == 1 && !Text.risky?(a.text)
      return "#{Text.p(a.text)} = #{Text.p(b.text)}" if kinds.uniq.size == 1 || kinds.include?(nil)
      raise Unsupported, "cannot compare #{a.type} with #{b.type}" if a.type.collection? && b.type.collection?

      a.type.opt && b.type.opt ? "#{Text.p(a.text)} = NIL /\\ #{Text.p(b.text)} = NIL" : "FALSE"
    end

    def send_to(object, name, args, node, env)
      a = args[0]
      text = Text.p(object.text)
      case [name, args.size]
      in [:==, 1] | [:eql?, 1] then return bool(equal(object, a))
      in [:!=, 1] then return bool(equal(object, a).then { |t| t.match?(/\A[^=]+ = [^=]+\z/) ? t.sub(" = ", " # ") : negate(t) })
      in [:nil?, 0] then return bool(object.type.opt ? "#{text} = NIL" : "FALSE")
      in [:freeze | :itself, 0] then return object
      in [:to_s, 0] if %i[str sym].include?(object.type.base) && !object.type.opt then return Val.of(object.text, Types::STR)
      in [:between?, 2] then return bool("#{Text.p(a.text)} <= #{text} /\\ #{text} <= #{Text.p(args[1].text)}")
      else nil
      end
      # The call fails in Ruby if the program gets here, and it must also fail in the check.
      return Val.of("Assert(FALSE, #{Text.quote("nil has no method #{name}")})", Types::NONE) unless object.type.base
      if object.type.base == :exc && name == :message
        fail!("the text of this message is not in the model", node) unless object.type.arg[1]
        return Val.of(object.text, Types::STR)
      end

      val =
        case object.type.base
        when :int then integer(object, text, name, args)
        when :str then string(object, text, name, args)
        when :seq, :tuple, :unord, :set, :hash, :rec then collection(object, text, name, args, node, env)
        end
      risk(val || unknown(object, name, node), can_fail?(object, name, args, node))
    end

    def can_fail?(object, name, args, node)
      operand = args.any? { |a| a.type.opt || a.type.base.nil? } && !%i[include? member? === key? has_key? value? has_value? count [] fetch].include?(name)
      operand || object.type.opt ||
        (%i[/ % div modulo].include?(name) && !args[0].text.match?(/\A[1-9]\d*\z/)) ||
        (name == :fetch && args.size == 1 && !known_key?(object.type, args[0])) ||
        (%i[sum min max].include?(name) && !node.block && object.type.element.opt)
    end

    def integer(object, text, name, args)
      a = args[0]
      return if a && ![:int, nil].include?(a.type.base)

      b = a && Text.p(a.text)
      return bool("#{text} #{COMPARE[name]} #{b}") if a && COMPARE.key?(name)
      return int("#{text} #{ARITHMETIC[name]} #{b}") if a && ARITHMETIC.key?(name)

      case [name, args.size]
      in [:-@, 0] then int("-#{text}")
      in [:abs, 0] then int("IF #{text} < 0 THEN -#{text} ELSE #{text}")
      in [:succ, 0] then int("#{text} + 1")
      in [:pred, 0] then int("#{text} - 1")
      in [:to_i | :to_int, 0] then int("#{text} + 0")
      in [:zero?, 0] then bool("#{text} = 0")
      in [:positive?, 0] then bool("#{text} > 0")
      in [:negative?, 0] then bool("#{text} < 0")
      in [:even?, 0] then bool("#{text} % 2 = 0")
      in [:odd?, 0] then bool("#{text} % 2 = 1")
      in [:clamp, 2]
        int("IF #{text} < #{b} THEN #{a.text} ELSE IF #{text} > #{Text.p(args[1].text)} THEN #{args[1].text} ELSE #{object.text}")
      else nil
      end
    end

    def string(object, text, name, args)
      case [name, args.size]
      in [:+, 1] if args[0].type.base == :str then Val.of("#{text} \\o #{Text.p(args[0].text)}", Types::STR)
      in [:size | :length, 0] then int("Len(#{object.text})")
      in [:empty?, 0] then bool("#{text} = \"\"")
      else nil
      end
    end

    # The set to go through, and the block items for one member of that set.
    def walk(object)
      i = fresh({ seq: :i, tuple: :i, set: :x }.fetch(object.type.base, :k))
      s = Text.p(object.text)
      item = Val.of("#{s}[#{i}]", object.type.element, object.elems, object.elems)
      case object.type.base
      when :set then [i, object.text, [item.with(text: i)]]
      when :hash, :rec then [i, "DOMAIN #{s}", [Val.of(i, object.type.key), item]]
      else [i, "DOMAIN #{s}", [item]]
      end
    end

    def collection(object, text, name, args, node, env)
      a = args[0]
      base = object.type.base == :tuple ? :seq : object.type.base
      count = base == :set ? "Cardinality(#{object.text})" : (base == :seq ? "Len(#{object.text})" : "Cardinality(DOMAIN #{text})")
      empty = base == :set ? "{}" : "<<>>"
      case [name, args.size]
      in [:size | :length, 0] then return int(count)
      in [:count, 0] unless node.block then return int(count)
      in [:empty?, 0] then return bool("#{text} = #{empty}")
      in [:none?, 0] unless node.block then return bool("#{text} = #{empty}")
      in [:any?, 0] unless node.block then return any(object)
      in [:dup | :clone, 0] then return object.with(top: {})
      in [:select | :filter | :reject, 0]
        chosen = select(object, node, env, SELECT[name])
        return chosen unless base == :set

        # Set#select returns an Array, and the order of a set is not in the model.
        x = fresh(:x)
        return Val.of("[#{x} \\in #{chosen.text} |-> #{x}]", unordered(object.type.element), {}, object.elems)
      in [:map | :collect, 0] then return map(object, node, env)
      in [:any? | :all? | :none? | :count | :sum | :min | :max | :find | :detect | :index | :find_index, 0]
        return search(object, name, node, env)
      in [:to_set | :uniq, 0] unless node.block then return to_set(object, node) unless %i[hash rec].include?(base)
      else nil
      end
      case base
      when :seq then array_method(object, text, name, args, node, env)
      when :unord then a && name == :include? ? bool("#{Text.p(a.text)} \\in Range(#{object.text})") : nil
      when :set then set_method(object, text, name, args, node)
      else hash_method(object, text, name, args, node, env)
      end
    end

    def any(object)
      return bool("#{Text.p(object.text)} # #{object.type.base == :set ? '{}' : '<<>>'}") if %i[hash rec].include?(object.type.base)

      i, set, items = walk(object)
      bool("\\E #{i} \\in #{set} : #{truthy(items[0])}")
    end

    def select(object, node, env, wanted)
      i, set, items = walk(object)
      base = object.type.base
      if %i[seq tuple].include?(base)
        items = [items[0].with(text: i)]
        set = nil
      end
      test = test_block(node, items, env)
      test = negate(test) unless wanted
      type = { tuple: Types.seq(object.type.element), rec: as_hash(object.type) }.fetch(base, object.type).solid
      text =
        case base
        when :seq, :tuple then "SelectSeq(#{object.text}, LAMBDA #{i} : #{test})"
        when :set then "{#{i} \\in #{Text.p(set)} : #{test}}"
        else "Keep(#{object.text}, {#{i} \\in #{set} : #{test}})"
        end
      Val.of(text, type, {}, object.elems)
    end

    def search(object, name, node, env)
      i, set, items = walk(object)
      set = Text.p(set) if object.type.base == :set
      value = -> { node.block ? yield_to(node, items, env) : items[0] }
      test = -> { test_block(node, items, env) }
      ordered = %i[seq tuple].include?(object.type.base)
      case name
      when :any? then bool("\\E #{i} \\in #{set} : #{test.()}")
      when :all? then bool("\\A #{i} \\in #{set} : #{test.()}")
      when :none? then bool("~(\\E #{i} \\in #{set} : #{test.()})")
      when :count then int("Cardinality({#{i} \\in #{set} : #{test.()}})")
      when :sum then value.().then { |v| int("Sum([#{i} \\in #{set} |-> #{v.text}])") if [:int, nil].include?(v.type.base) }
      when :min, :max
        return if node.block || ![:int, nil].include?(items[0].type.base)

        Val.of("#{name == :min ? 'MinOf' : 'MaxOf'}({#{items[0].text} : #{i} \\in #{set}})", Types::INT.nilable)
      when :find, :detect
        return unless ordered

        Val.of("FirstAt(#{object.text}, {#{i} \\in #{set} : #{test.()}})", object.type.element.nilable, object.elems, object.elems)
      else
        return unless ordered && node.block

        position("{#{i} \\in #{set} : #{test.()}}")
      end
    end

    # The Ruby index of the first item, from the set of its TLA+ indexes.
    def position(indexes)
      let(:found, Val.of("MinOf(#{indexes})", Types::INT.nilable)) { |v| "IF #{Text.p(v.text)} = NIL THEN NIL ELSE #{Text.p(v.text)} - 1" }
        .then { |t| Val.of(t, Types::INT.nilable) }
    end

    def unordered(element) = Type.new(:unord, false, element)

    def map(object, node, env)
      i, set, items = walk(object)
      v = yield_to(node, items, env)
      ordered = %i[seq tuple].include?(object.type.base)
      Val.of("[#{i} \\in #{set} |-> #{v.text}]", ordered ? Types.seq(v.type) : unordered(v.type), {}, v.top.merge(v.elems))
    end

    def to_set(object, node)
      return object.with(top: {}) if object.type.base == :set
      fail!("a set of #{object.type} is not supported", node) unless %i[seq tuple unord].include?(object.type.base)

      Val.of(object.text == "<<>>" ? "{}" : "Range(#{object.text})", Types.set(object.type.element), {}, object.elems)
    end

    def array_method(object, text, name, args, node, env)
      a = args[0]
      b = a && Text.p(a.text)
      # These are first because the parts of a tuple can have types that do not join.
      case [name, args.size]
      in [:[] | :at, 1] if a.type.base == :int then return index(object, a, node)
      in [:first, 0] then return index(object, int("0"), node)
      in [:last, 0] then return index(object, int("-1"), node)
      in [:to_a | :entries, 0] then return object
      else nil
      end
      type = Types.seq(object.type.element)
      list = ->(t, ty = type) { Val.of(t, ty, {}, args.reduce(object.elems) { |h, v| h.merge(v.elems) }) }
      case [name, args.size]
      in [:include? | :member?, 1] then bool("#{b} \\in Range(#{object.text})")
      in [:count, 1] then int("Cardinality({#{i = fresh(:i)} \\in DOMAIN #{text} : #{text}[#{i}] = #{b}})")
      in [:index | :find_index, 1] then position("{#{i = fresh(:i)} \\in DOMAIN #{text} : #{text}[#{i}] = #{b}}")
      in [:+, 1] if %i[seq tuple].include?(a.type.base) then list.("#{text} \\o #{b}", type | Types.seq(a.type.element))
      in [:-, 1] if %i[seq tuple].include?(a.type.base)
        list.("SelectSeq(#{object.text}, LAMBDA #{x = fresh(:x)} : #{x} \\notin Range(#{a.text}))")
      in [:compact, 0] then list.("SelectSeq(#{object.text}, LAMBDA #{x = fresh(:x)} : #{x} # NIL)", Types.seq(type.arg.solid))
      in [:reverse, 0] then list.("Reverse(#{object.text})")
      in [:take, 1] | [:first, 1] then list.("SubSeq(#{object.text}, 1, #{least(b, "Len(#{object.text})")})")
      in [:drop, 1] then list.("SubSeq(#{object.text}, #{b} + 1, Len(#{object.text}))")
      else nil
      end
    end

    def least(a, b) = "IF #{a} < #{b} THEN #{a} ELSE #{b}"

    def set_method(object, text, name, args, node)
      a = args[0] or return
      b = Text.p(a.text)
      return bool("#{b} \\in #{text}") if %i[include? member? === contain?].include?(name)
      return unless a.type.base == :set || (a.type.base == :seq && %i[| + union & intersection - difference merge].include?(name))

      other = to_set(a, node)
      b = Text.p(other.text)
      joined = ->(op) { Val.of("#{text} #{op} #{b}", object.type | other.type, {}, object.elems.merge(other.elems)) }
      case name
      when :|, :+, :union, :merge then joined.("\\cup")
      when :&, :intersection then joined.("\\cap")
      when :-, :difference then joined.("\\")
      when :subset?, :<= then bool("#{text} \\subseteq #{b}")
      when :superset?, :>= then bool("#{b} \\subseteq #{text}")
      when :disjoint? then bool("#{text} \\cap #{b} = {}")
      when :intersect? then bool("#{text} \\cap #{b} # {}")
      end
    end

    def hash_method(object, text, name, args, node, env)
      a = args[0]
      case [name, args.size]
      in [:[], 1] then index(object, a, node)
      in [:key? | :has_key? | :include? | :member?, 1] then bool("#{Text.p(a.text)} \\in DOMAIN #{text}")
      in [:value? | :has_value?, 1] then bool("#{Text.p(a.text)} \\in Range(#{object.text})")
      in [:fetch, 1]
        return index(object, a, node) if known_key?(object.type, a)

        Val.of("#{text}[#{a.text}]", object.type.element, object.elems, object.elems)
      in [:fetch, 2]
        Val.of("IF #{Text.p(a.text)} \\in DOMAIN #{text} THEN #{text}[#{a.text}] ELSE #{args[1].text}",
               object.type.element | args[1].type, object.elems.merge(args[1].top), object.elems.merge(args[1].elems))
      in [:keys, 0] then Val.of("(DOMAIN #{text})", Types.set(object.type.key))
      in [:values, 0] then Val.of(object.text, unordered(object.type.element), {}, object.elems)
      in [:to_h, 0] unless node.block then object.with(top: {})
      in [:merge, 1] if %i[hash rec].include?(a.type.base) then merge(object, a)
      in [:transform_values, 0]
        i, set, items = walk(object)
        v = yield_to(node, [items[1]], env)
        type = object.type.base == :rec ? object.type.with(arg: object.type.arg.transform_values { v.type }) : Types.hash(object.type.key, v.type)
        Val.of("[#{i} \\in #{set} |-> #{v.text}]", type, {}, v.top.merge(v.elems))
      else nil
      end
    end
  end
end
