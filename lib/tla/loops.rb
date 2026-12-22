# frozen_string_literal: true

module Tla
  # A loop becomes a RECURSIVE operator. Its parameters are the variables that the loop changes,
  # and its result is a tuple with their last values.
  module Loops
    MAX_LOOP_PASSES = 30

    # What is known about a loop after a pass. Each pass can find more, so repeat until nothing is new.
    # carried: [:ivar or :local, name] => Val; moved: variables changed in place => nested?;
    # inside: locals that get their first value in the loop; exits: kind => Val
    Loop = Struct.new(:carried, :moved, :inside, :exits, :valued) do
      def shape
        [carried.transform_values { |v| [v.type, v.top.keys.to_set, v.elems.keys.to_set] }, moved, inside, exits.keys, valued]
      end
    end

    private

    def while_loop(node, env, &k)
      wanted = node.is_a?(Prism::WhileNode)
      iterate(node, env, k) do |e, again, stop|
        test = lambda do |_, e1|
          condition(node.predicate, e1) do |c, e2|
            go = node.begin_modifier? ? -> { again.(nil_val, e2) } : -> { ev(node.statements, e2, &again) }
            leave = -> { stop.(nil_val, e2) }
            c = negate(c) unless wanted
            next (c == "TRUE" ? go : leave).call if %w[TRUE FALSE].include?(c)

            choose(c, go.(), leave.())
          end
        end
        next test.(nil_val, e) unless node.begin_modifier?

        ev(node.statements, e.with(jumps: e.jumps.merge(nxt: test)), &test)
      end
    end

    def endless_loop(node, env, &k)
      block = node.block
      fail!("loop needs a block without parameters", node) unless block.is_a?(Prism::BlockNode) && block_names(block).empty?
      iterate(node, env, k, block: []) { |e, again, _| ev(block.body, e, &again) }
    end

    # A list that is not known now, such as `@list.each` or `@n.times`.
    def each_in_list(node, args, env, &k)
      names = block_names(node.block)
      ev_all([node.receiver, *args], env) do |(object, last), e|
        let(:list, object) do |list|
          start, final, item = list_items(node, list, last)
          iterate(node, e, k, block: names, start: start, reads: list.top.keys) do |e2, again, stop, i|
            items = spread_items(names, node.name == :each_with_index ? [item.(i), int("#{i} - 1")] : [item.(i)], node)
            inner = names.zip(items).reduce(e2) { |acc, (n, v)| acc.local(n, v || nil_val) }
            choose("#{i} <= #{Text.p(final)}", ev(node.block.body, inner, &again), stop.(no_result(node.name), e2))
          end
        end
      end
    end

    # The first index, the last index, and the item at an index.
    def list_items(node, list, last)
      number = ->(i) { int(i) }
      s = Text.p(list.text)
      case [node.name, list.type.base]
      in [:times, :int] then ["1", list.text, ->(i) { int("#{i} - 1") }]
      in [:upto, :int] then [list.text, last.text, number]
      in [:each | :each_with_index, :seq | :tuple | nil]
        ["1", "Len(#{list.text})", ->(i) { Val.of("#{s}[#{i}]", list.type.element, list.elems, list.elems) }]
      in [:each, :set] if (ends = node.receiver.then { |r| range_ends(r, list) }) then [*ends, number]
      else fail!("`#{node.name}` on #{list.type} is not supported, because the order of its items is not in the model", node)
      end
    end

    def range_ends(node, list)
      node = strip(node)
      return unless node.is_a?(Prism::RangeNode)

      # The text of a range value is (from..to), unless `let` gave it a name.
      m = list.text.match(/\A\((.+)\.\.(.+)\)\z/) or fail!("write the ends of this range in variables first", node)
      [m[1], m[2]]
    end

    # Runs the block to write one round of the loop. The block calls `again` or `stop` at the end of the round.
    # `block` has the parameter names if the body is a Ruby block, which has its own locals.
    def iterate(node, env, k, block: nil, start: nil, reads: [], &round)
      names = @names
      state = Loop.new({}, {}, Set.new, {}, false)
      MAX_LOOP_PASSES.times do
        @names = names.dup
        text, label, params, found = loop_pass(env, state, block, start, round)
        if (changed = found.moved.keys & reads).any?
          fail!("the block changes @#{changed[0]} while the loop goes through it. Use .dup.#{node.name}", node)
        end
        if found.shape == state.shape
          risky = !block || node.name == :loop || Text.risky?(text)
          return loop_text(env, found, text, label, params, start, risky, block, k)
        end

        state = found
      end
      fail!("the types in this loop grow without end", node)
    end

    def loop_pass(env, state, block, start, round)
      label = fresh(:Loop)
      counter = fresh(:i) if start
      params = state.carried.to_h { |key, v| [key, v.with(text: fresh(key[1]))] }
      entry = loop_env(env, state, params)
      found = Loop.new(state.carried.dup, state.moved.dup, state.inside.dup, {}, false)
      leave = lambda do |e|
        e = e.with(locals: e.locals.slice(*entry.locals.keys).merge(entry.locals.slice(*block))) if block
        observe(env, entry, e, found)
        params.keys.map { |kind, name| (kind == :ivar ? e.ivars : e.locals)[name].text }
      end
      again = lambda do |v, e|
        next force(v) { again.(nil_val, e) } if Text.risky?(v.text)

        "#{label}(#{[*("#{counter} + 1" if start), *leave.(e)].then { |a| a.empty? ? ['0'] : a }.join(', ')})"
      end
      exit = lambda do |kind, v, e|
        v = nil_val if v.text.start_with?(Expressions::NO_RESULT)
        values = leave.(e)
        old = found.exits[kind]
        found.exits[kind] = old ? v.with(type: join(old.type, v.type), top: old.top.merge(v.top), elems: old.elems.merge(v.elems)) : v
        found.valued ||= v.text != "NIL"
        tag = Text.quote(kind.is_a?(Array) ? "raise #{kind[1]}" : kind.to_s) if state.exits.size > 1
        tuple([*tag, *(v.text if state.valued), *values])
      end
      stop = ->(v, e) { exit.(:done, v, e) }
      jumps = env.jumps.to_h { |name, _| [name, ->(v, e) { exit.(name == :rse ? [:rse, *v.type.arg] : name, v, e) }] }
      text = round.(entry.with(jumps: jumps.merge(nxt: again, brk: stop)), again, stop, counter)
      [text, label, [*counter, *params.values.map(&:text)].then { |p| p.empty? ? [fresh(:i)] : p }, found]
    end

    def tuple(parts) = parts.size == 1 ? parts[0] : (parts.empty? ? "0" : "<<#{parts.join(', ')}>>")

    # The environment at the start of a round, or after the loop.
    def loop_env(env, state, vals)
      ivars, locals = vals.partition { |(kind, _), _| kind == :ivar }.map { |part| part.to_h { |(_, name), v| [name, v] } }
      stamps = state.moved.to_h { |name, nested| [name, [tick, nested ? tick : env.versions[name][1]]] }
      env.with(ivars: env.ivars.merge(ivars), locals: env.locals.merge(locals, state.inside.to_h { |n| [n, :unset] }),
               versions: env.versions.merge(stamps))
    end

    # Records what one path through the round changed.
    def observe(env, entry, e, found)
      e.ivars.each { |name, v| carry(found, [:ivar, name], env.ivars[name], v) unless v.equal?(entry.ivars[name]) }
      e.locals.each do |name, v|
        next if v.equal?(entry.locals[name])

        env.locals[name].is_a?(Val) ? carry(found, [:local, name], env.locals[name], v) : found.inside << name
      end
      e.versions.each do |name, (any, nested)|
        old = entry.versions[name]
        found.moved[name] ||= nested != old[1] if any != old[0]
      end
    end

    def carry(found, key, before, now)
      old = found.carried[key] || before
      found.carried[key] = Val.new(nil, join(old.type, now.type), old.top.merge(now.top), old.elems.merge(now.elems))
    end

    def loop_text(env, found, body, label, params, start, risky, block, k)
      first = [*start, *found.carried.keys.map { |kind, name| (kind == :ivar ? env.ivars : env.locals)[name].text }]
      first = ["0"] if first.empty?
      result = risk(int("#{label}(#{first.join(', ')})"), risky)
      rest = let(:result, result) { |r| after_loop(env, found, r.text, block, k) }
      head = "RECURSIVE #{label}(#{params.map { '_' }.join(', ')})"
      call = "#{label}(#{params.join(', ')}) =="
      return "LET #{head} #{call} #{body} IN #{rest}" if @flat.positive?

      "LET #{head}\n    #{call}\n      #{Text.block('      ', body).lstrip}\nIN #{Text.block('   ', rest).lstrip}"
    end

    def after_loop(env, found, result, block, k)
      kinds = found.exits.keys
      size = (kinds.size > 1 ? 1 : 0) + (found.valued ? 1 : 0) + found.carried.size
      part = ->(i) { size == 1 ? result : "#{result}[#{i}]" }
      offset = size - found.carried.size
      vals = found.carried.each_with_index.to_h { |(key, v), i| [key, v.with(text: part.(offset + i + 1))] }
      after = loop_env(env, found, vals)
      after = after.with(locals: after.locals.slice(*env.locals.keys)) if block
      ends = kinds.sort_by { |kind| kind == :done ? 1 : 0 }.map do |kind|
        v = found.exits[kind]
        v = v.with(text: part.(offset)) if found.valued
        target = kind == :done ? k : env.jumps[kind.is_a?(Array) ? :rse : kind]
        ["#{part.(1)} = #{Text.quote(kind.is_a?(Array) ? "raise #{kind[1]}" : kind.to_s)}", -> { target.(v, after) }]
      end
      # A loop that has no way out never gives a result, so what follows it does not matter.
      return k.(nil_val, after) if ends.empty?

      *others, (_, final) = ends
      others.reverse.reduce(final) { |no, (test, yes)| -> { choose(test, yes.(), no.()) } }.call
    end
  end
end
