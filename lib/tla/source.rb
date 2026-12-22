# frozen_string_literal: true

require "prism"

module Tla
  Method = Struct.new(:name, :node, :line, :public, :signature, :marked)

  # Finds the state, the methods and the constants of a Ruby file.
  # The model is the single class in the file, or the top level if there is no class.
  class Source
    attr_reader :name, :setup, :constructor, :methods, :constants, :readers, :aliases, :ivars, :exceptions

    def initialize(code, name)
      @name = name
      result = Prism.parse(code)
      unless result.success?
        error = result.errors.first
        raise Unsupported.new("Ruby syntax error: #{error.message}", error.location.start_line)
      end

      @lines = code.lines
      @methods = {}
      @constants = {}
      @readers = []
      @exceptions = {}
      @setup = []
      @aliases = code.scan(/^\s*#\s*@rbs!\s*type\s+(\w+)\s*=\s*(.+?)\s*$/).to_h { |n, t| [n.to_sym, t] }
      @ivars = []
      read(model(result.value.statements))
      @constructor = @methods.delete(:initialize)
    end

    # With an `# @invariant` comment in the file, only the methods with that comment are invariants.
    def invariants
      marked = methods.values.select(&:marked)
      marked.any? ? marked : methods.values.select { |m| m.public && m.name.end_with?("?") }
    end

    def only_reads?(method, seen = [])
      return true if seen.include?(method.name)

      nodes = [method.node.body]
      while (node = nodes.pop)
        nodes.concat(node.compact_child_nodes)
        return false if node.class.name.match?(/InstanceVariable\w*(Write|Target)Node|Index\w+WriteNode/)
        next unless node.is_a?(Prism::CallNode)
        return false if node.name.end_with?("!") && node.name != :! || [:[]=, *Methods::MUTATORS].include?(node.name)

        own = methods[node.name] if node.receiver.nil? || node.receiver.is_a?(Prism::SelfNode)
        return false if own && !only_reads?(own, [*seen, method.name])
      end
      true
    end

    private

    def fail!(message, node) = raise(Unsupported.new(message, node.location.start_line))

    def model(body)
      constants = body.body.grep(Prism::ConstantWriteNode)
      holders = body.body.reject { |n| exception?(n) }.select { |n| n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode) }
      return body if holders.empty?

      body.body.each { |n| read_exception(n) if exception?(n) }
      fail!("put one class in the file. The second one is here", holders[1]) if holders.size > 1

      holder = holders[0]
      fail!("a class with a superclass is not supported", holder.superclass) if holder.is_a?(Prism::ClassNode) && holder.superclass
      read_constants(constants)
      @name = holder.name.to_s
      holder.body ? model(holder.body) : fail!("the class is empty", holder)
    end

    def read_constants(nodes) = nodes.each { |n| exception?(n) ? read_exception(n) : @constants[n.name] = n.value }

    # `class Closed < StandardError; end` or `Closed = Class.new(StandardError)`
    def exception?(node)
      case node
      when Prism::ClassNode then !node.superclass.nil? && node.body.nil?
      when Prism::ConstantWriteNode
        call = node.value
        call.is_a?(Prism::CallNode) && call.name == :new && call.receiver.is_a?(Prism::ConstantReadNode) && call.receiver.name == :Class
      end
    end

    def read_exception(node)
      parent = node.is_a?(Prism::ClassNode) ? node.superclass : node.value.arguments&.arguments&.first
      fail!("write the parent class of this exception", node) unless parent.respond_to?(:name)
      @exceptions[node.name.to_s] = parent.name.to_s
    end

    def read(body)
      visible = true
      body.body.each do |node|
        case node
        when Prism::DefNode then add(node, visible)
        when ->(n) { exception?(n) } then read_exception(node)
        when Prism::ConstantWriteNode then read_constants([node])
        when Prism::CallNode
          if node.receiver.nil? && %i[private protected public].include?(node.name)
            targets = node.arguments&.arguments
            targets ? targets.each { |t| mark(t, node.name == :public) } : visible = node.name == :public
          elsif node.receiver.nil? && node.name == :attr_reader then @readers.concat(node.arguments.arguments.map { |a| a.unescaped.to_sym })
          elsif node.receiver.nil? && %i[require require_relative].include?(node.name) then next
          else @setup << node
          end
        else @setup << node
        end
      end
      collect_ivars(body)
    end

    def mark(target, public)
      case target
      when Prism::DefNode then add(target, public)
      when Prism::SymbolNode then @methods.fetch(target.unescaped.to_sym) { fail!("no method #{target.unescaped}", target) }.public = public
      else fail!("this form of private is not supported", target)
      end
    end

    def add(node, public)
      fail!("def self.#{node.name} is not supported", node) if node.receiver
      line = node.location.start_line
      @methods[node.name] = Method.new(node.name, node, line, public, signature(line), comments(line).any? { |l| l.match?(/#\s*@invariant\b/) })
    end

    def comments(line) = @lines[0...(line - 1)].reverse.take_while { |l| l.match?(/^\s*#/) }

    def signature(line)
      comments(line).filter_map { |l| l[/^\s*#:\s*(.+?)\s*$/, 1] }.first
    end

    def collect_ivars(node)
      @ivars |= [node.name.to_s.delete_prefix("@").to_sym] if node.class.name.include?("InstanceVariable")
      node.compact_child_nodes.each { |n| collect_ivars(n) }
    end
  end
end
