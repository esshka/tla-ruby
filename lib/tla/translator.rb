# frozen_string_literal: true

module Tla
  # A translated value. top and elems record which variables share this object or its elements, as
  # { variable => version }, because a change made in place is visible through each of them.
  Val = Struct.new(:text, :type, :top, :elems) do
    def self.of(text, type, top = {}, elems = {})
      new(text, type, type.collection? ? top : {}, type.nested? ? elems : {})
    end

    def with(**changes) = self.class.new(*to_h.merge(changes).values)
  end

  # rescues has the class names of each rescue around the code.
  Env = Struct.new(:locals, :ivars, :jumps, :versions, :stack, :rescues) do
    def with(**changes) = self.class.new(*to_h.merge(changes).values)
    def local(name, val) = with(locals: locals.merge(name => val))
    def ivar(name, val) = with(ivars: ivars.merge(name => val))
  end

  # The code changes state, returns or raises, so it is not one plain value.
  class Impure < Unsupported; end

  Action = Struct.new(:name, :method, :binders, :types)
  Model = Struct.new(:tla, :start, :actions, :invariants, :types, :notes, keyword_init: true)

  # Runs each Ruby method on symbols instead of values, and writes the result as TLA+.
  # `ev` is in continuation style: the block gets the value and the new environment, and returns the text
  # of everything that follows. So an `if` that returns early puts the rest of the method in one branch only.
  # ponytail: the rest is copied into both branches of an `if` that changes state. Merge the branches if models get too big.
  class Translator
    include Expressions
    include Methods
    include Exceptions
    include Loops

    MAX_PASSES = 30
    NIL_VAL = Val.of("NIL", Types::NIL)
    RESERVED = (Parser::KEYWORDS + Compiler::BUILTINS.keys + Compiler::NAMES.keys + Methods::HELPERS.keys +
                %w[Init Next Spec vars NIL Seq SelectSeq Real Permutations SortSeq ToString TLCGet TLCSet
                   JavaTime TLCEval RandomElement Any BOOLEAN WITH ASSUMPTION AXIOM LEMMA PROOF BY OBVIOUS QED]).freeze

    def self.translate(code, name) = new(Source.new(code, name)).translate

    def initialize(source)
      @source = source
      @types = source.ivars.to_h { |name| [name, Types::NONE] }
      raise Unsupported, "the file has no state. Set an instance variable, such as `@count = 0`" if @types.empty?
    end

    # The type of each variable depends on the methods, and the methods depend on the types.
    # So repeat until the types stay the same.
    def translate
      MAX_PASSES.times do
        before = @types
        model = pass
        return model if @types == before
      end
      raise Unsupported, "the types of the instance variables grow without end"
    end

    private

    def pass
      @globals = RESERVED.to_set
      @names = Set.new
      @impure = {}.compare_by_identity
      @flat = 0
      @clock = 0
      @notes = []
      @shallow = @nested = nil
      @var_names = @source.ivars.to_h { |name| [name, global(name)] }
      @const_vals = {}
      constants = @source.constants.map { |name, node| constant(name, node) }
      predicates = @source.invariants
      readers, actions = (@source.methods.values.select(&:public) - predicates).partition { |m| @source.only_reads?(m) }
      @notes << "not checked, because they only read state: #{readers.map(&:name).join(', ')}" if readers.any?
      start = @source.constructor ? parameters(@source.constructor) : []
      init = init_text
      actions = actions.map { |m| action(m) }
      invariants = predicates.filter_map { |m| invariant(m) }
      fail_shared if @shallow && @nested
      assemble(constants, init, actions, invariants, start)
    end

    def global(name)
      text = name.to_s.gsub(/\W/, "")
      text = "m#{text}" unless text.match?(/\A_*[A-Za-z]/) && !text.match?(/\A[WS]F_/)
      unique(text, @globals).tap { |n| @globals << n }
    end

    def fresh(name) = unique(name.to_s.gsub(/\W/, "").sub(/\A_*(?=\d|\z)/, "x"), @globals | @names).tap { |n| @names << n }

    def unique(text, taken)
      return text unless taken.include?(text)

      (1..).each { |i| return "#{text}_#{i}" unless taken.include?("#{text}_#{i}") }
    end

    def nil_val = NIL_VAL
    def tick = @clock += 1
    def indent(text) = text.gsub("\n", "\n  ")
    def done(text) = text.delete("\x01\x02")

    def start_env(ivars)
      Env.new({}, ivars, { ret: PURE, rse: PURE }, Hash.new([0, 0]), [], [])
    end

    def state_env
      start_env(@types.to_h { |name, type| [name, Val.of(@var_names[name], type)] })
    end

    def constant(name, node)
      @names = Set.new
      val = capture(start_env({}), scoped: true) { |env, k| ev(node, env, &k) }
      text = global(name)
      @const_vals[name] = Val.of(text, val.type, { name => [0, 0] }, { name => [0, 0] })
      "#{text} == #{done(val.text)}"
    rescue Impure => e
      raise Unsupported.new(e.message, e.line || node.location.start_line)
    end

    def init_text
      @names = Set.new
      env = start_env(@types.to_h { |name, _| [name, NIL_VAL] })
      finish = lambda do |v, e|
        next force(v) { finish.(nil_val, e) } if Text.risky?(v.text)

        settle(e)
        Text.bullets(e.ivars.map { |name, v| "#{@var_names[name]} = #{Text.right(v.text)}" })
      end
      method = @source.constructor
      binders = method ? parameters(method) : []
      env = bind_parameters(env, binders).with(jumps: { ret: finish, rse: ->(*) { "FALSE" } })
      body = Prism::StatementsNode === method&.node&.body ? method.node.body.body : []
      text = done(sequence([*@source.setup, *body], env, &finish))
      binders.empty? ? text : "\\E #{binder_text(binders)} :\n  #{indent(text)}"
    end

    def action(method)
      @names = Set.new
      binders = parameters(method)
      name = global(method.name)
      changes = false
      finish = lambda do |v, e|
        next force(v) { finish.(nil_val, e) } if Text.risky?(v.text)

        settle(e)
        same, changed = e.ivars.partition { |var, v| v.text == @var_names[var] }
        next "FALSE" if changed.empty?

        changes = true
        items = changed.map { |var, v| "#{@var_names[var]}' = #{Text.right(v.text)}" }
        items << "UNCHANGED #{same.size == 1 ? @var_names[same[0][0]] : "<<#{same.map { |var, _| @var_names[var] }.join(', ')}>>"}" if same.any?
        Text.bullets(items)
      end
      env = bind_parameters(state_env, binders).with(jumps: { ret: finish, rse: finish }, stack: [method.name])
      text = done(ev(method.node.body, env, &finish))
      unless changes
        @notes << "line #{method.line}: `#{method.name}` never changes state, so it is not an action"
        return
      end
      head = binders.empty? ? name : "#{name}(#{binders.map { |b| b[:text] }.join(', ')})"
      [Action.new(name, method, binders, binders.map { |b| b[:type] }), "#{head} ==\n  #{indent(text)}"]
    end

    def invariant(method)
      if method.node.parameters
        @notes << "line #{method.line}: `#{method.name}` has parameters, so it is not an invariant"
        return
      end
      @names = Set.new
      failure = ->(v, _) { "Assert(FALSE, #{v.text})" }
      val = capture(state_env, scoped: true) do |env, k|
        finish = ->(v, e) { k.(Val.of(truthy(v), Types::BOOL), e) }
        ev(method.node.body, env.with(jumps: { ret: finish, rse: failure }, stack: [method.name]), &finish)
      end
      name = global(method.name.to_s.delete_suffix("?"))
      [name, method, "#{name} == #{done(val.text)}"]
    rescue Impure => e
      raise Unsupported.new("`#{method.name}` is an invariant, so it must only read state. #{e.message}", method.line)
    end

    def settle(env)
      env.ivars.each { |name, v| @types = @types.merge(name => @types[name] | v.type) }
    end

    def fail_shared
      raise Unsupported.new("line #{@shallow} puts the same inner object in two places, and this line changes an inner " \
                            "object in place. Build a new inner object in one of them", @nested)
    end

    def parameters(method)
      node = method.node.parameters or return []
      extra = [node.rest, node.keyword_rest, node.block, *node.posts].compact
      raise Unsupported.new("`#{method.name}` has a parameter form that is not supported", method.line) if extra.any?

      positional = [*node.requireds, *node.optionals]
      return [] if positional.empty? && node.keywords.empty?

      unless method.signature
        raise Unsupported.new("`#{method.name}` needs parameter types. Write `#: (Integer) -> void` above it, or make it private", method.line)
      end
      types = Types.parse_method(method.signature, @source.aliases)
      domains = positional.each_with_index.to_h { |p, i| [p.name, types[:positional][i]] }
      node.keywords.each { |p| domains[p.name] = types[:keywords][p.name] }
      domains.map do |name, domain|
        raise Unsupported.new("`#{method.name}` has no type for `#{name}`", method.line) unless domain

        { name: name, text: fresh(name), type: domain[0], set: domain[1] }
      end
    rescue Unsupported => e
      raise Unsupported.new(e.message, e.line || method.line)
    end

    def bind_parameters(env, binders) = binders.reduce(env) { |e, b| e.local(b[:name], Val.of(b[:text], b[:type])) }
    def binder_text(binders) = binders.map { |b| "#{b[:text]} \\in #{b[:set]}" }.join(", ")

    def assemble(constants, init, actions, invariants, start)
      actions = actions.compact
      raise Unsupported, "the file has no public method that changes state" if actions.empty?

      steps = actions.map do |a, _|
        next a.name if a.binders.empty?

        "\\E #{binder_text(a.binders)} : #{a.name}(#{a.binders.map { |b| b[:text] }.join(', ')})"
      end
      body = [init, *actions.map(&:last), *invariants.map(&:last), *constants].join("\n")
      helpers = Methods.helper_text(body)
      vars = @var_names.values.join(", ")
      nil_used = [body, helpers, *steps].any? { |t| t.match?(/\bNIL\b/) }
      definitions = [helpers, *constants].reject(&:empty?)
      tla = <<~TLA
        ---- MODULE #{@source.name} ----
        EXTENDS Integers, Sequences, FiniteSets, TLC
        #{"CONSTANT NIL\n" if nil_used}VARIABLES #{vars}
        vars == <<#{vars}>>
        #{"\n#{definitions.join("\n")}\n" if definitions.any?}
        Init ==
          #{indent(init)}

        #{actions.map(&:last).join("\n\n")}

        Next ==
          #{steps.map { |s| "\\/ #{s}" }.join("\n  ")}

        Spec == Init /\\ [][Next]_vars

        #{invariants.map(&:last).join("\n")}
        ====
      TLA
      Model.new(tla: tla, start: start, actions: actions.to_h { |a, _| [a.name, a] }, notes: @notes, types: @types,
                invariants: invariants.to_h { |name, method, _| [name, method] })
    end
  end
end
