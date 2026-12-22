# frozen_string_literal: true

module Tla
  # raise, rescue, ensure and retry. The class of an exception is always known during translation,
  # so the matching rescue clause is known too. The type of an exception is [class name, message is known].
  module Exceptions
    BUILT_IN = ->(name) { Object.const_defined?(name) && Object.const_get(name).then { |c| c.is_a?(Class) && c <= Exception } }

    private

    def exception(name, text, known: true) = Val.of(text, Type.new(:exc, false, [name, known]))

    def raise_exception(node, args, env)
      first, message = args
      return throw_to_rescue(env.locals[:$!] || exception("RuntimeError", '"unhandled exception"'), env) unless first

      if first.is_a?(Prism::CallNode) && first.name == :new && constant_name(first.receiver)
        message = first.arguments&.arguments&.first
        first = first.receiver
      end
      name = constant_name(first)
      if !name && [Prism::StringNode, Prism::InterpolatedStringNode].none? { |c| first.is_a?(c) }
        return ev(first, env) { |v, e| v.type.base == :exc ? throw_to_rescue(v, e) : fail!("this form of raise is not supported", node) }
      end
      message = first unless name
      text = message.is_a?(Prism::StringNode) ? message.unescaped : message&.slice || name
      throw_to_rescue(exception(name || "RuntimeError", Text.quote(text.gsub(/\s+/, " ")), known: message.nil? || message.is_a?(Prism::StringNode)), env)
    end

    def throw_to_rescue(val, env) = env.jumps[:rse].(val, env)

    def constant_name(node)
      node.name.to_s if node.is_a?(Prism::ConstantReadNode) || node.is_a?(Prism::ConstantPathNode)
    end

    def ancestors(name, node)
      names = [name]
      names << @source.exceptions[names.last] while @source.exceptions.key?(names.last)
      fail!("exception class #{names.last} is not defined in this file", node) unless BUILT_IN.(names.last)
      names + Object.const_get(names.last).ancestors.map(&:to_s)
    end

    def rescued?(name, env, node) = env.rescues.any? { |names| (names & ancestors(name, node)).any? }

    def begin_rescue(node, env, k)
      return with_ensure(node, env, k) { |e, k2| rescue_body(node, e, k2) } unless contains?(node.rescue_clause, Prism::RetryNode)

      with_ensure(node, env, k) do |env2, k2|
        iterate(node, env2, k2) do |e, again, stop|
          # `next` and `break` in this body belong to the loop around it.
          jumps = e.jumps.merge(rty: again).reject { |name, _| %i[nxt brk].include?(name) }
          rescue_body(node, e.with(jumps: jumps), stop)
        end
      end
    end

    def rescue_body(node, env, k)
      clauses = []
      clause = node.rescue_clause
      while clause
        names = clause.exceptions.map { |c| constant_name(c) || fail!("write the class name in rescue", c) }
        clauses << [names.empty? ? ["StandardError"] : names, clause]
        clause = clause.subsequent
      end
      protect(node, env, k, clauses.map { |names, c| [names, c.reference, c.statements] }, node.statements, node.else_clause)
    end

    # clauses: [class names, variable, statements]
    def protect(node, env, k, clauses, body, otherwise)
      restore = ->(e) { e.with(jumps: env.jumps, rescues: env.rescues) }
      finish = ->(v, e) { k.(v, restore.(e)) }
      handler = lambda do |v, e|
        known = ancestors(v.type.arg[0], node)
        clause = clauses.find { |names, _, _| (names & known).any? } or next env.jumps[:rse].(v, restore.(e))
        _, variable, statements = clause
        inner = restore.(e).local(:$!, v)
        fail!("this form of rescue is not supported", node) if variable && !variable.is_a?(Prism::LocalVariableTargetNode)
        inner = inner.local(variable.name, v) if variable
        ev(statements, inner) { |r, e2| finish.(r, e2.with(locals: e2.locals.except(:$!))) }
      end
      guarded = env.with(jumps: env.jumps.merge(rse: handler), rescues: [*env.rescues, clauses.flat_map(&:first)])
      ev(body, guarded) { |v, e| otherwise ? ev(otherwise.statements, restore.(e), &finish) : finish.(v, e) }
    end

    # Puts the ensure body before each way out.
    def with_ensure(node, env, k)
      return yield(env, k) unless node.ensure_clause

      through = lambda do |way_out|
        lambda do |v, e|
          ev(node.ensure_clause.statements, e.with(jumps: env.jumps, rescues: env.rescues)) { |_, e2| way_out.(v, e2) }
        end
      end
      yield env.with(jumps: env.jumps.transform_values(&through)), through.(k)
    end

    def contains?(node, type)
      node && (node.is_a?(type) || node.compact_child_nodes.any? { |n| contains?(n, type) })
    end

    # If a rescue around this call can catch its error, makes a branch for the error.
    # Without a rescue the error stops the check, so no branch is necessary.
    def checked(object, name, args, node, env, &k)
      return k.(object, args) if env.rescues.empty?

      let(:object, object) do |o|
        found = failures(o, name, args).select { |_, error| rescued?(error, env, node) }
        solid = found.any? { |_, error| error == "NoMethodError" } ? o.with(type: o.type.solid) : o
        operands = found.any? { |_, error| %w[TypeError ArgumentError].include?(error) } ? args.map { |a| a.with(type: a.type.solid) } : args
        found.reverse.reduce(-> { k.(solid, operands) }) do |rest, (test, error)|
          -> { choose(test, throw_to_rescue(exception(error, Text.quote(error), known: false), env), test == "TRUE" ? "" : rest.()) }
        end.call
      end
    end

    # The errors that this call can raise, as [condition, class name].
    def failures(object, name, args)
      safe = %i[== != nil? ! itself freeze eql? dup].include?(name)
      text = Text.p(object.text)
      a = args[0]
      is_nil = ->(v) { v.type.base ? "#{Text.p(v.text)} = NIL" : "TRUE" }
      number = %i[int str].include?(object.type.base)
      [
        ([is_nil.(object), "NoMethodError"] if object.type.opt && !safe),
        ([is_nil.(a), "TypeError"] if number && a&.type&.opt && Methods::ARITHMETIC.key?(name)),
        ([is_nil.(a), "ArgumentError"] if number && a&.type&.opt && Methods::COMPARE.key?(name)),
        (["#{Text.p(a.text)} = 0", "ZeroDivisionError"] if object.type.base == :int && a&.type&.base == :int &&
          %i[/ % div modulo].include?(name) && !a.text.match?(/\A[1-9]\d*\z/)),
        (["#{Text.p(a.text)} \\notin DOMAIN #{text}", "KeyError"] if name == :fetch && args.size == 1 &&
          %i[hash rec].include?(object.type.base) && !known_key?(object.type, a))
      ].compact
    end
  end
end
