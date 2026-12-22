# frozen_string_literal: true

require "set"
require_relative "../lib/tla"

# Finds all states of a class by running its real Ruby code. It uses the translator only for the list of
# actions and their argument sets, so a wrong translation of a method body gives a different result.
module Oracle
  RUNTIME_ERRORS = [NoMethodError, TypeError, ArgumentError, IndexError, KeyError, ZeroDivisionError, FrozenError].freeze

  module_function

  def run(code, limit:) = catch(:done) { explore(code, limit) }

  def explore(code, limit)
    model = Tla::Translator.translate(code, "Main")
    klass = Module.new.tap { |m| m.module_eval(code) }.then { |m| m.const_get(m.constants.first) }
    actions = model.actions.values.map { |a| [a.method.name, arguments(a.binders)] }
    invariants = model.invariants.values.map(&:name)
    seen = Set.new
    queue = []
    visit = lambda do |object|
      next unless seen.add?(state(object))

      invariants.each { |name| throw :done, [:invariant, nil] unless object.public_send(name) }
      throw :done, [:limit, nil] if seen.size >= limit

      queue << Marshal.dump(object.instance_variables.to_h { |n| [n, object.instance_variable_get(n)] })
    end
    arguments(model.start).each { |args| visit.(klass.new(*args)) }
    until queue.empty?
      dump = queue.shift
      actions.each do |name, lists|
        lists.each do |args|
          object = klass.allocate
          Marshal.load(dump).each { |n, v| object.instance_variable_set(n, v) }
          begin
            object.public_send(name, *args)
          rescue StandardError => e
            # An exception that the model raises itself only ends the action.
            raise if RUNTIME_ERRORS.include?(e.class)
          end
          visit.(object)
        end
      end
    end
    [:ok, seen.size]
  rescue *RUNTIME_ERRORS
    [:error, nil]
  end

  def state(object) = object.instance_variables.to_h { |n| [n, object.instance_variable_get(n)] }

  def arguments(binders)
    return [[]] if binders.empty?

    lists = binders.map { |b| eval(Tla::Show.ruby(evaluate(b[:set]), Tla::Types.set(b[:type]))).to_a }
    lists[0].product(*lists.drop(1))
  end

  def evaluate(text)
    spec = Tla::Parser.parse("---- MODULE V ----\nCONSTANT NIL\nV == #{text}\n====")
    compiler = Tla::Compiler.new(spec, "NIL" => Tla::ModelValue.new("NIL"))
    compiler.send(:entry, "t = s = nil; #{compiler.send(:call_op, 'V', [], 's')}", "").call
  end
end
