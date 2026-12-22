# frozen_string_literal: true

module Tla
  # Ruby syntax, except method calls on values.
  module Expressions
    private

    def fail!(message, node) = raise(Unsupported.new(message, node.location.start_line))

    # Runs code that must give one value and change nothing. The block gets the environment and a continuation.
    def capture(env, scoped: false)
      type = Types::NONE
      top = {}
      elems = {}
      @flat += 1
      finish = lambda do |v, e|
        raise Impure, "The code changes state here." unless e.ivars == env.ivars && e.versions == env.versions
        unless env.locals.all? { |n, val| e.locals[n].equal?(val) } && (scoped || e.locals.size == env.locals.size)
          raise Impure, "The code sets a local variable here."
        end

        type = join(type, v.type)
        top = top.merge(v.top)
        elems = elems.merge(v.elems)
        v.text
      end
      text = yield env.with(jumps: env.jumps.transform_values { PURE }), finish
      Val.of(text, type, top, elems)
    ensure
      @flat -= 1
    end
    PURE = ->(*) { raise Impure, "`return`, `next` or `raise` is not possible here." }

    def join(a, b)
      a | b
    rescue Unsupported => e
      raise Impure, e.message
    end

    # First tries to make one plain value. If the code changes state, continues inside each branch.
    def branch(node, env, k, &code)
      unless @impure[node]
        begin
          val = capture(env, &code)
        rescue Impure
          @impure[node] = true
        end
      end
      val ? k.(val, env) : code.(env, k)
    end

    def sequence(nodes, env, &k)
      return k.(nil_val, env) if nodes.empty?

      head, *tail = nodes
      ev(head, env) do |v, e|
        next k.(v, e) if tail.empty?

        Text.risky?(v.text) ? force(v) { sequence(tail, e, &k) } : sequence(tail, e, &k)
      end
    end

    def ev_all(nodes, env, done = [], &k)
      return k.(done, env) if nodes.empty?

      ev(nodes[0], env) do |v, e|
        done.each do |old|
          root = [*old.top.keys, *old.elems.keys].find { |n| e.versions[n] != env.versions[n] }
          fail!("this changes @#{root} while the same line also uses it. Use two lines", nodes[0]) if root
        end
        ev_all(nodes.drop(1), e, [*done, v], &k)
      end
    end

    # Checks that `node` can be evaluated two times.
    def pure!(node, env)
      capture(env) { |e, finish| ev(node, e, &finish) }
    rescue Impure
      fail!("this part of the assignment changes state. Put it on its own line", node)
    end

    # Computes a value that nothing uses, because the computation can fail.
    def force(val, &body)
      val.text.start_with?(NO_RESULT) ? body.() : let(:unused, val) { body.() }
    end
    NO_RESULT = 'Assert(FALSE, "the result of '

    def risk(val, risky = true) = risky && !Text.risky?(val.text) ? val.with(text: "\x02#{val.text}") : val

    # Gives `val` a name if it is not already simple, so that its text is not copied.
    def let(name, val, &body)
      return body.(val) if Text.atomic?(val.text) && val.text.size < 30 && !Text.risky?(val.text)

      mark = "\x01#{fresh(name)}\x01"
      Text.let(mark, val.text, body.(val.with(text: mark)), flat: @flat.positive?)
    end

    def choose(condition, yes, no) = Text.choose(condition, yes, no, flat: @flat.positive?)

    def truthy(v)
      return v.type.opt ? "#{Text.p(v.text)} = TRUE" : v.text if v.type.base == :bool
      return "FALSE" if v.type.base.nil? && v.type.opt

      v.type.opt ? "#{Text.p(v.text)} # NIL" : "TRUE"
    end

    def negate(text) = { "TRUE" => "FALSE", "FALSE" => "TRUE" }[text] || "~#{Text.p(text)}"
    def bool(text) = Val.of(text, Types::BOOL)

    # `a && b` as a condition, where the parts can have any type.
    def condition(node, env, &k)
      case node
      when Prism::ParenthesesNode
        return condition(node.body.body[0], env, &k) if node.body.is_a?(Prism::StatementsNode) && node.body.body.size == 1
      when Prism::AndNode, Prism::OrNode
        sides = [node.left, node.right].map { |n| pure_condition(n, env) }
        return k.(logic(node, *sides), env) if sides.all?
      when Prism::CallNode
        return condition(node.receiver, env) { |c, e| k.(negate(c), e) } if node.name == :! && node.receiver
      end
      ev(node, env) { |v, e| k.(truthy(v), e) }
    end

    def pure_condition(node, env)
      capture(env) { |e, finish| condition(node, e) { |c, e2| finish.(bool(c), e2) } }.text
    rescue Impure
      nil
    end

    def logic(node, left, right)
      and_node = node.is_a?(Prism::AndNode)
      return and_node ? right : "TRUE" if left == "TRUE"
      return and_node ? "FALSE" : right if left == "FALSE"

      "#{Text.p(left)} #{and_node ? '/\\' : '\\/'} #{Text.p(right)}"
    end

    def ev(node, env, &k)
      case node
      when nil, Prism::NilNode then k.(nil_val, env)
      when Prism::StatementsNode then sequence(node.body, env, &k)
      when Prism::ParenthesesNode then ev(node.body, env, &k)
      when Prism::BeginNode
        protected = node.rescue_clause || node.ensure_clause
        protected ? branch(node, env, k) { |e, k2| begin_rescue(node, e, k2) } : ev(node.statements, env, &k)
      when Prism::RescueModifierNode
        branch(node, env, k) { |e, k2| protect(node, e, k2, [[["StandardError"], nil, node.rescue_expression]], node.expression, nil) }
      when Prism::RetryNode then env.jumps[:rty].(nil_val, env)
      when Prism::WhileNode, Prism::UntilNode then while_loop(node, env, &k)
      when Prism::IntegerNode then k.(Val.of(node.value.to_s, Types::INT), env)
      when Prism::TrueNode then k.(bool("TRUE"), env)
      when Prism::FalseNode then k.(bool("FALSE"), env)
      when Prism::StringNode then k.(Val.of(Text.quote(node.unescaped), Types::STR), env)
      when Prism::SymbolNode then k.(Val.of(Text.quote(node.unescaped), Types.sym([node.unescaped.to_sym])), env)
      when Prism::ArrayNode then array(node, env, &k)
      when Prism::HashNode, Prism::KeywordHashNode then hash(node, env, &k)
      when Prism::RangeNode then range(node, env, &k)
      when Prism::ConstantReadNode
        k.(@const_vals.fetch(node.name) { fail!("constant #{node.name} is not supported", node) }, env)
      when Prism::InstanceVariableReadNode then k.(read_ivar(node.name.to_s.delete_prefix("@").to_sym, env), env)
      when Prism::LocalVariableReadNode then k.(read_local(node.name, env, node), env)
      when Prism::ItLocalVariableReadNode then k.(read_local(:it, env, node), env)
      when Prism::IfNode
        if_else(node, env, k, node.statements, node.subsequent)
      when Prism::UnlessNode then if_else(node, env, k, node.else_clause, node.statements)
      when Prism::ElseNode then ev(node.statements, env, &k)
      when Prism::CaseNode then case_when(node, env, k)
      when Prism::AndNode, Prism::OrNode then and_or(node, env, k)
      when Prism::ReturnNode then jump(node, env, :ret)
      when Prism::NextNode then env.jumps[:nxt] ? jump(node, env, :nxt) : fail!("`next` is not supported here", node)
      when Prism::BreakNode then env.jumps[:brk] ? jump(node, env, :brk) : fail!("`break` is not supported here", node)
      when Prism::CallNode then call(node, env, &k)
      else write(node, env, &k)
      end
    rescue Unsupported => e
      e.line ||= node&.location&.start_line
      raise
    end

    def jump(node, env, kind)
      args = node.arguments&.arguments || []
      fail!("return one value. Use an array for more", node) if args.size > 1

      ev(args[0], env) { |v, e| e.jumps[kind].(v, e) }
    end

    def read_ivar(name, env)
      version = env.versions[name]
      env.ivars.fetch(name).then { |v| v.with(**shares(v, name => version)) }
    end

    def shares(val, roots)
      { top: val.type.collection? ? val.top.merge(roots) : {}, elems: val.type.nested? ? val.elems.merge(roots) : {} }
    end

    def read_local(name, env, node)
      val = env.locals[name] or return nil_val
      fail!("`#{name}` gets its first value inside a loop. Give it a value before the loop", node) if val == :unset
      stale = val.top.find { |root, version| env.versions[root] != version } ||
              val.elems.find { |root, version| env.versions[root][1] != version[1] }
      fail!("`#{name}` points into @#{stale[0]}, which changed after `#{name}` was set. Copy it first with .dup", node) if stale
      val
    end

    def if_else(node, env, k, yes, no)
      branch(node, env, k) do |env2, k2|
        condition(node.predicate, env2) do |c, e|
          choose(c, c == "FALSE" ? "" : ev(yes, e, &k2), c == "TRUE" ? "" : ev(no, e, &k2))
        end
      end
    end

    def and_or(node, env, k)
      and_node = node.is_a?(Prism::AndNode)
      branch(node, env, k) do |env2, k2|
        ev(node.left, env2) do |l, e|
          if l.type == Types::BOOL && (right = pure_condition_value(node.right, e))
            next k2.(bool(logic(node, l.text, right)), e)
          end
          let(:left, l) do |left|
            kept = left.type.base == :bool || !and_node ? left : nil_val
            kept = kept.with(type: kept.type.solid) unless and_node
            stay = -> { k2.(kept, e) }
            go = -> { ev(node.right, e, &k2) }
            c = truthy(left)
            next (c == "TRUE") == and_node ? go.() : stay.() if %w[TRUE FALSE].include?(c)

            choose(c, and_node ? go.() : stay.(), and_node ? stay.() : go.())
          end
        end
      end
    end

    # The text of `node` if it is a plain value that is always true or false.
    def pure_condition_value(node, env)
      val = capture(env) { |e, finish| ev(node, e, &finish) }
      val.text if val.type == Types::BOOL
    rescue Impure
      nil
    end

    def case_when(node, env, k)
      fail!("write a value after `case`", node) unless node.predicate
      branch(node, env, k) do |env2, k2|
        ev(node.predicate, env2) do |subject, e|
          let(:subject, subject) do |s|
            node.conditions.reverse.reduce(-> { ev(node.else_clause, e, &k2) }) do |rest, arm|
              lambda do
                ev_all(arm.conditions, e) do |vals, e2|
                  tests = vals.map { |v| case_test(s, v) }.reject { |t| t == "FALSE" }
                  next rest.() if tests.empty?

                  choose(tests.size == 1 ? tests[0] : tests.map { |t| Text.p(t) }.join(" \\/ "), ev(arm.statements, e2, &k2), rest.())
                end
              end
            end.call
          end
        end
      end
    end

    def case_test(subject, val)
      val.type.base == :set ? "#{Text.p(subject.text)} \\in #{Text.p(val.text)}" : equal(subject, val)
    end

    def array(node, env, &k)
      ev_all(node.elements, env) do |vals, e|
        k.(sequence_of(vals, node), e)
      end
    end

    def sequence_of(vals, node)
      vals.each { |v| owned!(v, node) }
      type =
        begin
          Types.seq(vals.map(&:type).reduce(Types::NONE, :|))
        rescue Unsupported
          Type.new(:tuple, false, vals.map(&:type))
        end
      Val.of("<<#{vals.map(&:text).join(', ')}>>", type, {}, vals.reduce({}) { |h, v| h.merge(v.elems) })
    end

    def hash(node, env, &k)
      pairs = node.elements
      fail!("** is not supported in a hash", node) unless pairs.all?(Prism::AssocNode)
      symbols = pairs.map { |p| p.key.unescaped.to_sym if p.key.is_a?(Prism::SymbolNode) }
      values = pairs.map { |p| p.value.is_a?(Prism::ImplicitNode) ? p.value.value : p.value }
      ev_all([*pairs.map(&:key), *values], env) do |vals, e|
        keys = vals.take(pairs.size)
        items = vals.drop(pairs.size)
        items.each { |v| owned!(v, node) }
        elems = items.reduce({}) { |h, v| h.merge(v.elems) }
        next k.(Val.of("<<>>", Types.hash(Types::NONE, Types::NONE)), e) if pairs.empty?

        if symbols.all? && symbols.uniq.size == symbols.size
          type = Type.new(:rec, false, symbols.zip(items.map(&:type)).to_h)
          if symbols.all? { |s| s.match?(/\A[A-Za-z]\w*\z/) && !Parser::KEYWORDS.include?(s.name) }
            next k.(Val.of("[#{symbols.zip(items).map { |s, v| "#{s} |-> #{v.text}" }.join(', ')}]", type, {}, elems), e)
          end
        else
          type = Types.hash(keys.map(&:type).reduce(:|), items.map(&:type).reduce(:|))
        end
        text = keys.zip(items).reverse.map { |key, v| "(#{Text.p(key.text)} :> #{Text.p(v.text)})" }.join(" @@ ")
        k.(Val.of("(#{text})", type, {}, elems), e)
      end
    end

    # A range is used only to test or count its integers, so it is a set.
    def range(node, env, &k)
      fail!("a range needs a start and an end", node) unless node.left && node.right
      ev_all([node.left, node.right], env) do |(from, to), e|
        fail!("only a range of integers is supported", node) unless [from, to].all? { |v| [:int, nil].include?(v.type.base) }
        last = node.exclude_end? ? "#{Text.p(to.text)} - 1" : to.text
        last = (to.text.to_i - 1).to_s if node.exclude_end? && to.text.match?(/\A\d+\z/)
        k.(Val.of("(#{from.text}..#{Text.p(last)})", Types.set(Types::INT)), e)
      end
    end

    # Two variables must not hold the same array, hash or set, because TLA+ values do not alias.
    def owned!(val, node)
      return if val.top.empty?

      fail!("this line stores an object that @#{val.top.keys[0]} also holds. Store a copy with .dup", node)
    end

    def write(node, env, &k)
      case node
      when Prism::LocalVariableWriteNode, Prism::InstanceVariableWriteNode
        ev(node.value, env) { |v, e| assign(node, v, e, source: node.value, &k) }
      when Prism::MultiWriteNode
        fail!("this form of multiple assignment is not supported", node) if node.rest || node.rights.any?
        spread(node, env) do |vals, e|
          node.lefts.zip(vals).reduce(->(e2) { k.(nil_val, e2) }) do |rest, (target, v)|
            ->(e2) { assign(target, v || nil_val, e2) { |_, e3| rest.(e3) } }
          end.call(e)
        end
      when Prism::LocalVariableOperatorWriteNode, Prism::InstanceVariableOperatorWriteNode, Prism::IndexOperatorWriteNode
        place(node, env) do |target, e|
          old = target.(e)
          pure!(node.value, e) if node.is_a?(Prism::IndexOperatorWriteNode)
          ev(node.value, e) do |v, e2|
            checked(old, node.binary_operator, [v], node, e2) do |o, args|
              assign(node, send_to(o, node.binary_operator, args, node, nil), e2, &k)
            end
          end
        end
      when Prism::LocalVariableOrWriteNode, Prism::InstanceVariableOrWriteNode, Prism::IndexOrWriteNode
        conditional_write(node, env, false, &k)
      when Prism::LocalVariableAndWriteNode, Prism::InstanceVariableAndWriteNode, Prism::IndexAndWriteNode
        conditional_write(node, env, true, &k)
      else fail!("#{node.class.name[/\w+\z/].delete_suffix('Node').gsub(/(?<!^)([A-Z])/, ' \1').downcase} is not supported", node)
      end
    end

    def spread(node, env, &k)
      return ev_all(node.value.elements, env, &k) if node.value.is_a?(Prism::ArrayNode)

      ev(node.value, env) do |v, e|
        let(:parts, v) { |parts| k.(node.lefts.each_index.map { |i| index(parts, Val.of(i.to_s, Types::INT), node) }, e) }
      end
    end

    # The current value of the left side of `x op= y`.
    def place(node, env, &k)
      case node.class.name
      when /LocalVariable/ then k.(->(e) { read_local(node.name, e, node) }, env)
      when /InstanceVariable/ then k.(->(e) { read_ivar(node.name.to_s.delete_prefix("@").to_sym, e) }, env)
      else
        parts = [node.receiver, node.arguments.arguments[0]]
        parts.each { |n| pure!(n, env) }
        ev_all(parts, env) { |(r, i), e| k.(->(_) { index(r, i, node) }, e) }
      end
    end

    def conditional_write(node, env, when_set, &k)
      place(node, env) do |target, e|
        old = target.(e)
        keep = -> { k.(old, e) }
        set = -> { ev(node.value, e) { |v, e2| assign(node, v, e2, source: node.value, &k) } }
        c = truthy(old)
        next (c == "TRUE") == when_set ? set.() : keep.() if %w[TRUE FALSE].include?(c)

        choose(c, when_set ? set.() : keep.(), when_set ? keep.() : set.())
      end
    end

    # Puts `val` in a variable or an element. `depth` counts the elements between the variable and the change.
    def assign(target, val, env, source: nil, in_place: false, depth: 0, key: nil, &k)
      case target.class.name[/\w+\z/]
      when /\ALocalVariable/
        assign_local(target, val, env, source, in_place, depth, &k)
      when /\AInstanceVariable/
        assign_ivar(target, val, env, source, in_place, depth, &k)
      when /\A(Index|Call)/
        unless target.receiver && (target.class.name.include?("Index") || target.name.start_with?("["))
          fail!("this object is not in a variable, so the change is not supported", target)
        end
        owned!(val, target) unless in_place
        pure!(target.receiver, env)
        ev_all([target.receiver, *(target.arguments.arguments[0] unless key)], env) do |(container, own_key), e|
          key ||= own_key
          assign(target.receiver, put(container, key, val, target), e, in_place: true, depth: in_place ? depth + 1 : 0) { |_, e2| k.(val, e2) }
        end
      else fail!("this object is not in a variable, so the change is not supported", target)
      end
    end

    def assign_local(target, val, env, source, in_place, depth, &k)
      old = env.locals[target.name]
      if in_place && old && (old.top.any? || (depth.positive? && old.elems.any?))
        fail!("`#{target.name}` shares its object with another variable, so this change is not supported. " \
              "Change the instance variable directly, or copy first with .dup", target)
      end
      if source.is_a?(Prism::LocalVariableReadNode) && val.type.collection?
        mark = { source.name => [0, 0] }
        env = env.local(source.name, val.with(top: val.top.merge(mark)))
        val = val.with(top: val.top.merge(mark))
      end
      let(target.name, val) { |v| k.(v, env.local(target.name, v)) }
    end

    def assign_ivar(target, val, env, source, in_place, depth, &k)
      name = target.name.to_s.delete_prefix("@").to_sym
      fail!("an exception in an instance variable is not supported", target) if val.type.base == :exc
      unless in_place
        owned!(val, target) unless val.top.keys == [name]
        @shallow ||= target.location.start_line if (val.elems.keys - [name]).any?
      end
      if in_place
        env = env.with(versions: env.versions.merge(name => [tick, depth.positive? ? tick : env.versions[name][1]]))
        @nested ||= target.location.start_line if depth.positive?
      end
      let(name, val.with(top: {}, elems: {})) do |v|
        e = env.ivar(name, v)
        if source.is_a?(Prism::LocalVariableReadNode) && v.type.collection?
          e = e.local(source.name, val.with(top: { name => e.versions[name] }))
        end
        k.(val.with(text: v.text), e)
      end
    end
  end
end
