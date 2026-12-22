# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../tla"

module Tla
  # Exit status: 0 no error, 11 deadlock, 12 invariant violated, 75 runtime error, 1 bad input, 2 not finished.
  class CLI
    STATUS = { ok: 0, deadlock: 11, invariant: 12, error: 75, limit: 2 }.freeze

    def self.run(argv) = new.run(argv)

    def run(argv)
      options = { limit: Checker::DEFAULT_LIMIT, all: false }
      parser = OptionParser.new do |o|
        o.banner = "Usage: tla FILE.rb [options]\n       tla FILE.tla [options]   (reads FILE.cfg)"
        o.on("--tla", "print the TLA+ module and stop") { options[:print] = true }
        o.on("--out DIR", "also write the .tla and .cfg files, for use with TLC") { |v| options[:out] = v }
        o.on("--json", "print the result as JSON") { options[:json] = true }
        o.on("--all", "do not stop at the first broken invariant") { options[:all] = true }
        o.on("--deadlock", "fail if a state has no next step") { options[:deadlock] = true }
        o.on("--max-states N", Integer, "stop after N states (default #{Checker::DEFAULT_LIMIT})") { |v| options[:limit] = v }
      end
      files = parser.parse(argv)
      @json = options[:json]
      @notes = []
      return warn(parser.help) || 1 unless files.size == 1

      @file = files[0]
      File.extname(@file) == ".tla" ? check_tla(options) : check_ruby(options)
    rescue Unsupported => e
      fail_with("#{@file}#{":#{e.line}" if e.line}: #{e.message}", e.line)
    rescue SyntaxError, Compiler::Unsupported, OptionParser::ParseError, SystemCallError => e
      fail_with(e.message)
    end

    private

    def fail_with(message, line = nil)
      @json ? puts(JSON.pretty_generate(status: "bad_input", message: message, line: line)) : warn("tla: #{message}")
      1
    end

    def check_ruby(options)
      name = File.basename(@file, ".rb").gsub(/\W/, "_").split("_").map(&:capitalize).join
      program = Program.new(File.read(@file), name)
      @model = program.model
      return puts(program.tla) || 0 if options[:print]

      write(options[:out], program, options) if options[:out]
      @notes.concat(@model.notes)
      if @model.invariants.empty? && !options[:deadlock]
        @notes << "there is no invariant. Write a public method such as `def valid? = @count >= 0`"
      end
      result = program.check(deadlock: options[:deadlock] || false, limit: options[:limit], all: options[:all])
      # Only a full search shows that an action can never run.
      unused = result.complete ? @model.actions.reject { |name, _| result.fired.key?(name) }.values : []
      unused.each { |a| @notes << "line #{a.method.line}: `#{a.method.name}` never ran, so the check says nothing about it" }
      report(result)
    end

    def write(dir, program, options)
      name = program.tla[/MODULE (\w+)/, 1]
      { "tla" => program.tla, "cfg" => program.cfg(deadlock: options[:deadlock] || false) }.each do |extension, text|
        path = File.join(dir, "#{name}.#{extension}")
        File.write(path, text)
        @notes << "wrote #{path}"
      end
    end

    def check_tla(options)
      spec = Parser.parse(File.read(@file))
      @variables = spec.variables
      report(Checker.new(spec, Config.parse(File.read(@file.sub(/\.tla\z/, ".cfg")), spec), limit: options[:limit], all: options[:all]).run)
    end

    def report(result)
      return print_json(result) if @json

      puts @notes.map { |n| "note: #{n}" }
      others = result.failures.reject { |name, _| result.status == :invariant && name == result.detail }
      puts headline(result), trace_text(result.trace)
      others.each { |name, trace| puts "", broken(name), trace_text(trace) }
      puts "", "#{result.generated} states generated, #{result.distinct} distinct, depth #{result.depth}"
      STATUS.fetch(result.status)
    end

    # The first state has all variables. The next ones have only the variables that changed.
    def trace_text(trace)
      shown = []
      trace.each_with_index.flat_map do |step, i|
        before, shown = shown, variables(step.state)
        ["", "#{i + 1}. #{step.label ? call(step.label) : 'start'}", *(shown - before)]
      end
    end

    def trace_json(trace)
      trace.map do |step|
        { step: step.label ? call(step.label).split("  ").first : "start", line: step.label && line_of(@model&.actions, step.label.first),
          state: variables(step.state).to_h { |v| v.strip.split(" = ", 2) } }
      end
    end

    def print_json(result)
      ruby_name = ->(items, name) { items ? items.fetch(name).then { |i| i.is_a?(Action) ? i.method.name : i.name } : name }
      broken = result.failures.map do |name, trace|
        { invariant: ruby_name.(@model&.invariants, name), line: line_of(@model&.invariants, name), trace: trace_json(trace) }
      end
      steps = (@model ? @model.actions.keys : result.fired.keys.compact).to_h { |name| [ruby_name.(@model&.actions, name), result.fired[name]] }
      puts JSON.pretty_generate(
        status: result.status, message: headline(result).lines.first.strip, broken: broken,
        trace: result.status == :invariant ? [] : trace_json(result.trace), complete: result.complete,
        checked: @model ? @model.invariants.values.map(&:name) : nil, steps_run: steps, notes: @notes,
        generated: result.generated, distinct: result.distinct, depth: result.depth
      )
      STATUS.fetch(result.status)
    end

    def line_of(items, name)
      item = items&.fetch(name)
      item.is_a?(Action) ? item.method.line : item&.line
    end

    def headline(result)
      case result.status
      when :ok then "OK. No error found."
      when :invariant then broken(result.detail)
      when :deadlock then "FAIL. Deadlock. No action can run after these steps:"
      when :limit then "NOT FINISHED. Stopped at #{result.detail} states . #{result.failures.empty? ? 'No error in them' : 'There are errors'}. Use smaller values or --max-states."
      else
        during = result.during
        place = during.is_a?(Array) ? "#{call(during)} fails" : (during ? "#{invariant(during)} fails" : "The first state fails")
        "FAIL. #{place}: #{@model ? result.detail.gsub('NIL', 'nil') : result.detail}#{"\nThe steps before it:" if result.trace.any?}"
      end
    end

    def broken(name) = "FAIL. #{invariant(name)} is false after these steps:"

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
