# frozen_string_literal: true

%w[parser runtime compiler checker types source text expressions exceptions methods loops translator].each { |f| require_relative "tla/#{f}" }

module Tla
  # The TLA+ model of a Ruby file, ready to check.
  class Program
    attr_reader :model

    def initialize(code, name = "Main")
      @model = Translator.translate(code, name)
    end

    def tla = @model.tla

    def check(deadlock: false, limit: Checker::DEFAULT_LIMIT, all: false)
      config = Config.new(init: "Init", next: "Next", invariants: @model.invariants.keys, deadlock: deadlock,
                          constants: { "NIL" => ModelValue.new("NIL") }, skip_stutter: true)
      Checker.new(Parser.parse(tla), config, limit: limit, all: all).run
    end

    def cfg(deadlock: false)
      ["SPECIFICATION Spec", ("CONSTANT NIL = NIL" if tla.include?("CONSTANT NIL")),
       *@model.invariants.keys.map { |n| "INVARIANT #{n}" }, "CHECK_DEADLOCK #{deadlock.to_s.upcase}"].compact.join("\n") + "\n"
    end
  end
end
