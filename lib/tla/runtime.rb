# frozen_string_literal: true

require "set"

module Tla
  class EvalError < StandardError; end

  # An opaque constant. It has no operators, so arithmetic on it fails.
  ModelValue = Struct.new(:name) do
    def inspect = name
    alias_method :to_s, :inspect
  end

  # A set that can be tested but not listed, such as Nat.
  class OpenSet
    def initialize(name, &test) = (@name, @test = name, test)
    def include?(value) = @test.call(value)
    def inspect = @name
  end

  # Operations on TLA+ values. Sets are Set, strings are String, functions are Hash.
  # A function whose domain is 1..n is always an Array, so that == is TLA+ equality.
  module Runtime
    EvalError = Tla::EvalError
    UNSET = Object.new.freeze
    INT = OpenSet.new("Int") { |v| v.is_a?(Integer) }
    NAT = OpenSet.new("Nat") { |v| v.is_a?(Integer) && v >= 0 }
    STRING = OpenSet.new("STRING") { |v| v.is_a?(String) }
    BOOLEAN = Set[true, false].freeze

    module_function

    def bad(value, wanted) = raise(EvalError, "expected #{wanted}, got #{Format.tla(value)}")
    def int(v) = v.is_a?(Integer) ? v : bad(v, "an integer")
    def truth(v) = v == true || (v == false ? false : bad(v, "a boolean"))
    def set(v) = v.is_a?(Set) ? v : bad(v, "a finite set")
    def seq(v) = v.is_a?(Array) ? v : bad(v, "a sequence")

    def member?(value, set)
      set.is_a?(Set) || set.is_a?(OpenSet) ? set.include?(value) : bad(set, "a set")
    end

    def mod(a, b) = int(b).positive? ? int(a) % b : bad(b, "a positive divisor")
    def div(a, b) = int(b).zero? ? raise(EvalError, "division by zero") : int(a) / b
    def range(a, b) = Set.new(int(a)..int(b))

    def function(hash)
      size = hash.size
      return hash unless size.zero? || (hash.key?(1) && (1..size).all? { |i| hash.key?(i) })

      (1..size).map { |i| hash[i] }
    end

    def domain(f)
      case f
      when Array then Set.new(1..f.size)
      when Hash then Set.new(f.keys)
      else bad(f, "a function")
      end
    end

    def pairs(f) = f.is_a?(Array) ? f.each_with_index.to_h { |v, i| [i + 1, v] } : (domain(f) && f)

    def apply(f, arg)
      case f
      when Array then return f[arg - 1] if arg.is_a?(Integer) && arg.between?(1, f.size)
      when Hash then return f[arg] if f.key?(arg)
      else bad(f, "a function")
      end
      raise EvalError, "#{Format.tla(arg)} is not in the domain of #{Format.tla(f)}"
    end

    def except(f, path, &block)
      key, *rest = path
      all = pairs(f)
      return f unless all.key?(key)

      old = all[key]
      function(all.merge(key => rest.empty? ? block.call(old) : except(old, rest, &block)))
    end

    def merge(f, g) = function(pairs(g).merge(pairs(f)))
    def concat(a, b) = a.is_a?(String) && b.is_a?(String) ? a + b : seq(a) + seq(b)
    def len(s) = s.is_a?(String) ? s.size : seq(s).size
    def head(s) = seq(s).empty? ? raise(EvalError, "Head of an empty sequence") : s.first
    def tail(s) = seq(s).empty? ? raise(EvalError, "Tail of an empty sequence") : s.drop(1)
    def subseq(s, from, to) = from > to ? [] : (from..to).map { |i| apply(seq(s), i) }

    def subsets(s)
      set(s).to_a.then { |a| Set.new((0..a.size).flat_map { |n| a.combination(n).map(&:to_set) }) }
    end

    def product(sets) = sets.map { |s| set(s).to_a }.then { |first, *rest| Set.new(first.product(*rest)) }

    def functions(from, to)
      keys = set(from).to_a
      return Set[[]] if keys.empty?

      Set.new(product([to] * keys.size).map { |values| function(keys.zip(values).to_h) })
    end

    def records(fields) = Set.new(product(fields.values).map { |values| fields.keys.zip(values).to_h })

    def choose(s)
      set(s).each { |v| return v if yield(v) }
      raise EvalError, "CHOOSE found no value"
    end

    def assert(ok, message) = truth(ok) || raise(EvalError, message.to_s)
  end

  module Format
    module_function

    def tla(v)
      case v
      when true then "TRUE"
      when false then "FALSE"
      when Array then "<<#{v.map { |e| tla(e) }.join(', ')}>>"
      when Set then "{#{v.map { |e| tla(e) }.sort.join(', ')}}"
      when Hash
        if v.keys.all? { |k| k.is_a?(String) && k.match?(/\A[a-zA-Z]\w*\z/) }
          "[#{v.sort.map { |k, e| "#{k} |-> #{tla(e)}" }.join(', ')}]"
        else
          "(#{v.map { |k, e| "#{tla(k)} :> #{tla(e)}" }.sort.join(' @@ ')})"
        end
      else v.inspect
      end
    end
  end
end
