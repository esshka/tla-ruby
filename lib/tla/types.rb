# frozen_string_literal: true

require "rbs"

module Tla
  class Unsupported < StandardError
    attr_accessor :line

    def initialize(message = nil, line = nil)
      super(message)
      @line = line
    end
  end

  # The static type of a Ruby value. `base` is nil until a value is seen. `opt` means that nil is possible.
  # arg: sym => Set of literals or nil; seq, set, unord => element; hash => [key, value, default];
  #      rec => { key => type }; tuple => [types]
  Type = Struct.new(:base, :opt, :arg) do
    def with(**changes) = self.class.new(*to_h.merge(changes).values)
    def nilable = with(opt: true)
    def solid = with(opt: false)
    def collection? = %i[seq set hash rec unord tuple].include?(base)
    def nested? = (base == :rec ? arg.values : base == :tuple ? arg : [element]).any?(&:collection?)
    def |(other) = Types.join(self, other)

    def element
      case base
      when :rec then arg.values.reduce(Types::NONE, :|)
      when :tuple then arg.reduce(Types::NONE, :|)
      when :hash then arg[1]
      when :seq, :set, :unord then arg
      else Types::NONE
      end
    end

    def key
      case base
      when :rec then Types.sym(arg.keys)
      when :hash then arg[0]
      else Types::NONE
      end
    end

    def to_s
      name = { nil => "nil", int: "Integer", bool: "bool", str: "String", sym: "Symbol", seq: "Array", set: "Set",
               hash: "Hash", rec: "Hash", unord: "list without order", tuple: "Array", exc: "exception" }[base]
      opt && base ? "#{name}?" : name
    end
  end

  module Types
    NONE = Type.new(nil, false, nil)
    NIL = Type.new(nil, true, nil)
    INT = Type.new(:int, false, nil)
    BOOL = Type.new(:bool, false, nil)
    STR = Type.new(:str, false, nil)

    module_function

    def sym(literals = nil) = Type.new(:sym, false, literals && Set.new(literals))
    def seq(element) = Type.new(:seq, false, element)
    def set(element) = Type.new(:set, false, element)
    def hash(key, value, default = "NIL") = Type.new(:hash, false, [key, value, default])

    def join(a, b)
      return b.with(opt: a.opt || b.opt) unless a.base
      return a.with(opt: a.opt || b.opt) unless b.base

      base, arg = join_solid(a, b)
      Type.new(base, a.opt || b.opt, arg)
    end

    def join_solid(a, b)
      case [a.base, b.base]
      in [:sym, :sym] then [:sym, a.arg && b.arg && (a.arg | b.arg)]
      in [:rec, :rec] if a.arg.keys.to_set == b.arg.keys.to_set then [:rec, a.arg.to_h { |k, t| [k, t | b.arg[k]] }]
      in [:rec | :hash, :rec | :hash]
        defaults = [a, b].select { |t| t.base == :hash }.map { |t| t.arg[2] }.uniq
        raise Unsupported, "one variable holds hashes with different defaults" if defaults.size > 1

        [:hash, [a.key | b.key, a.element | b.element, defaults[0] || "NIL"]]
      in [:tuple, :tuple] if a.arg.size == b.arg.size then [:tuple, a.arg.zip(b.arg).map { |x, y| x | y }]
      in [:tuple | :seq, :tuple | :seq] then [:seq, a.element | b.element]
      in [x, y] if x == y then [x, a.arg && (a.arg | b.arg)]
      else raise Unsupported, "one value can be #{a} or #{b}, but TLA+ cannot compare them"
      end
    end

    def parse_method(source, aliases)
      type = RBS::Parser.parse_method_type(source)&.type or raise Unsupported, "`#: #{source}` is empty"
      convert = ->(param) { domain(param.type, aliases) }
      { positional: (type.required_positionals + type.optional_positionals).map(&convert),
        keywords: type.required_keywords.merge(type.optional_keywords).transform_values(&convert) }
    rescue RBS::ParsingError => e
      raise Unsupported, "`#: #{source}` is not a valid RBS type: #{e.message[/Syntax error[^\n]*/]}"
    end

    # The type and the TLA+ set of the values that a parameter takes.
    def domain(node, aliases)
      sub = ->(n) { domain(n, aliases) }
      case node
      when RBS::Types::Literal then literal(node.literal)
      when RBS::Types::Bases::Bool then [BOOL, "BOOLEAN"]
      when RBS::Types::Bases::Nil then [NIL, "{NIL}"]
      when RBS::Types::Optional then sub.(node.type).then { |t, set| [t.nilable, "#{set} \\cup {NIL}"] }
      when RBS::Types::Union then union(node.types.map(&sub))
      when RBS::Types::Tuple
        parts = node.types.map(&sub)
        return [seq(NONE), "{<<>>}"] if parts.empty?
        return [seq(parts[0][0]), "{<<item>> : item \\in #{parts[0][1]}}"] if parts.size == 1

        [Type.new(:tuple, false, parts.map(&:first)), parts.map { |_, s| "(#{s})" }.join(" \\X ")]
      when RBS::Types::Record
        fields = node.all_fields.to_h { |k, (type, required)| required ? [k, sub.(type)] : raise(Unsupported, "field #{k} is optional") }
        [Type.new(:rec, false, fields.transform_values(&:first)), "[#{fields.map { |k, (_, s)| "#{k} : #{s}" }.join(', ')}]"]
      when RBS::Types::Alias
        source = aliases[node.name.name] or raise Unsupported, "type #{node} is not defined"
        sub.(RBS::Parser.parse_type(source))
      when RBS::Types::ClassInstance then generic(node, node.args.map(&sub))
      else raise Unsupported, "type #{node} has no list of values"
      end
    end

    def literal(value)
      case value
      when Integer then [INT, "{#{value}}"]
      when Symbol then [sym([value]), "{#{value.name.inspect}}"]
      when String then [STR, "{#{value.inspect}}"]
      else [BOOL, "{#{value.to_s.upcase}}"]
      end
    end

    def union(parts)
      type = parts.map(&:first).reduce(:|)
      simple, other = parts.map(&:last).partition { |s| s.match?(/\A\{[^{}]*\}\z/) }
      sets = simple.empty? ? other : ["{#{simple.map { |s| s[1..-2] }.join(', ')}}", *other]
      [type, sets.map { |s| s.include?(" \\X ") ? "(#{s})" : s }.join(" \\cup ")]
    end

    def generic(node, args)
      type, set = args[0]
      case node.name.name
      when :Integer then [INT, "-3..3"]
      when :String then [STR, '{"", "a", "b"}']
      when :Array then [seq(type), "UNION {[1..size -> #{set}] : size \\in 0..3}"]
      when :Set then [Types.set(type), "SUBSET (#{set})"]
      when :Hash then [hash(type, args[1][0]), "UNION {[keys -> #{args[1][1]}] : keys \\in SUBSET (#{set})}"]
      else raise Unsupported, "type #{node} has no list of values. Use literals, such as `:a | :b`"
      end
    end
  end

  # Turns a TLA+ value back to Ruby source, because the type keeps what TLA+ loses.
  module Show
    module_function

    def ruby(value, type)
      return "nil" if value.is_a?(ModelValue)

      case type.base
      when :sym then value.to_sym.inspect
      when :seq, :tuple, :unord
        items = value.is_a?(Hash) ? value.values : value
        "[#{items.each_with_index.map { |v, i| ruby(v, type.base == :tuple ? type.arg[i] : type.element) }.join(', ')}]"
      when :set then "Set[#{value.map { |v| ruby(v, type.element) }.sort.join(', ')}]"
      when :rec, :hash then hash(value, type)
      else value.inspect
      end
    end

    def hash(value, type)
      pairs = value.is_a?(Array) ? value.each_with_index.map { |v, i| [i + 1, v] } : value.to_a
      items = pairs.map do |k, v|
        shown = ruby(v, type.base == :rec ? type.arg.fetch(k.to_sym) : type.element)
        type.key.base == :sym && !k.is_a?(ModelValue) ? "#{k.to_sym.inspect[1..]}: #{shown}" : "#{ruby(k, type.key)} => #{shown}"
      end
      "{#{items.sort.join(', ')}}"
    end
  end
end
