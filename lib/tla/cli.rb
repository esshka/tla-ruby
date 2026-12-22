# frozen_string_literal: true

require "optparse"
require_relative "../tla"

module Tla
  # Exit status: 0 no error, 11 deadlock, 12 invariant violated, 75 runtime error, 1 bad input, 2 not finished.
  class CLI
    STATUS = { ok: 0, deadlock: 11, invariant: 12, error: 75, limit: 2 }.freeze

    def self.run(argv) = new.run(argv)

    def run(argv)
      options = { limit: Checker::DEFAULT_LIMIT }
      parser = OptionParser.new do |o|
        o.banner = "Usage: tla FILE.rb [options]\n       tla FILE.tla [options]   (reads FILE.cfg)"
        o.on("--tla", "print the TLA+ module and stop") { options[:print] = true }
        o.on("--out DIR", "also write the .tla and .cfg files, for use with TLC") { |v| options[:out] = v }
        o.on("--deadlock", "fail if a state has no next step") { options[:deadlock] = true }
        o.on("--max-states N", Integer, "stop after N states (default #{Checker::DEFAULT_LIMIT})") { |v| options[:limit] = v }
      end
      files = parser.parse(argv)
      return warn(parser.help) || 1 unless files.size == 1

      @file = files[0]
      File.extname(@file) == ".tla" ? check_tla(options) : check_ruby(options)
    rescue Unsupported => e
      fail_with("#{@file}#{":#{e.line}" if e.line}: #{e.message}")
    rescue SyntaxError, Compiler::Unsupported, OptionParser::ParseError, SystemCallError => e
      fail_with(e.message)
    end

    private

    def fail_with(message) = warn("tla: #{message}") || 1

    def check_ruby(options)
      name = File.basename(@file, ".rb").gsub(/\W/, "_").split("_").map(&:capitalize).join
      program = Program.new(File.read(@file), name)
      @model = program.model
      return puts(program.tla) || 0 if options[:print]

      write(options[:out], program, options) if options[:out]
      puts @model.notes.map { |n| "note: #{n}" }
      if @model.invariants.empty? && !options[:deadlock]
        puts "note: there is no invariant. Write a public method such as `def valid? = @count >= 0`"
      end
      report(program.check(deadlock: options[:deadlock] || false, limit: options[:limit]))
    end

    def write(dir, program, options)
      name = program.tla[/MODULE (\w+)/, 1]
      { "tla" => program.tla, "cfg" => program.cfg(deadlock: options[:deadlock] || false) }.each do |extension, text|
        path = File.join(dir, "#{name}.#{extension}")
        File.write(path, text)
        puts "wrote #{path}"
      end
    end

    def check_tla(options)
      spec = Parser.parse(File.read(@file))
      @variables = spec.variables
      report(Checker.new(spec, Config.parse(File.read(@file.sub(/\.tla\z/, ".cfg")), spec), limit: options[:limit]).run)
    end

    def report(result)
      puts headline(result)
      result.trace.each_with_index do |step, i|
        puts "", "#{i + 1}. #{step.label ? call(step.label) : 'start'}", variables(step.state)
      end
      puts "", "#{result.generated} states generated, #{result.distinct} distinct, depth #{result.depth}"
      STATUS.fetch(result.status)
    end

    def headline(result)
      case result.status
      when :ok then "OK. No error found."
      when :invariant then "FAIL. #{invariant(result.detail)} is false after these steps:"
      when :deadlock then "FAIL. Deadlock. No action can run after these steps:"
      when :limit then "NOT FINISHED. Stopped at #{result.detail} states and found no error in them. Use smaller values or --max-states."
      else
        during = result.during
        place = during.is_a?(Array) ? "#{call(during)} fails" : (during ? "#{invariant(during)} fails" : "The first state fails")
        "FAIL. #{place}: #{@model ? result.detail.gsub('NIL', 'nil') : result.detail}#{"\nThe steps before it:" if result.trace.any?}"
      end
    end

    def invariant(name)
      method = @model&.invariants&.fetch(name)
      method ? "#{method.name} (#{@file}:#{method.line})" : name
    end

    def call(label)
      name, args = label
      action = @model&.actions&.fetch(name)
      shown = args.each_with_index.map { |v, i| action ? Show.ruby(v, action.types[i]) : Format.tla(v) }
      text = "#{action ? action.method.name : name}#{"(#{shown.join(', ')})" if shown.any?}"
      action ? "#{text}  #{@file}:#{action.method.line}" : text
    end

    def variables(state)
      return @variables.zip(state).map { |n, v| "   #{n} = #{Format.tla(v)}" } unless @model

      @model.types.zip(state).map { |(n, type), v| "   @#{n} = #{Show.ruby(v, type)}" }
    end
  end
end
