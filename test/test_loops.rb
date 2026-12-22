# frozen_string_literal: true

require "minitest/autorun"
require_relative "oracle"

class TestLoops < Minitest::Test
  # Each body is an action of one class, with its expected status.
  BODIES = {
    "i = 0\nwhile i < @n\ni += 1\nend\n@a = [i]" => :ok,
    "until @a.empty?\n@n = @a.pop\nend" => :ok,
    "while (x = @a.shift)\nnext if x == 1\n@n = x\nbreak if x == 2\nend" => :ok,
    "@n = 0 if @n > 3\nbegin\n@n += 1\nend while @n < 3" => :ok,
    "loop do\nbreak if @n >= 3\n@n += 1\nend" => :ok,
    "x = loop do\n@n = (@n + 1) % 4\nbreak @n + 1 if @n.even?\nend\n@a = [x]" => :ok,
    "@a.each { |x| @n = x if x > @n }" => :ok,
    "@a.each_with_index { |x, i| return @n = i if x == 2 }\n@n = 3" => :ok,
    "@n.times { |i| @a[i] = i }" => :ok,
    "0.upto(@n) { |i| @a << i if @a.size < 3 }" => :ok,
    "(0...@n).each { |i| @n -= 1 if i == 1 }" => :ok,
    "x = 5\n@a.each { |x| @n = x }\n@n = 0 if x != 5" => :ok,
    "[1, 2, 3, 4, 5].each { |i| @n = i if @a.include?(i) }" => :ok,
    "i = 0\nwhile i < 2\nj = 0\nwhile j < 2\n@n = (@n + i + j) % 4\nj += 1\nend\ni += 1\nend" => :ok,
    "total = 0\n@a.each { |x| total += x }\n@n = total % 4" => :ok,
    "@n = biggest(@a)" => :ok,
    "@a.each { |x| check(x) }\n@n = 0" => :ok,
    "begin\ncheck(@n)\n@n = 0\nrescue Closed => e\n@w = e.message\nend" => :ok,
    "begin\ncheck(@n)\nrescue ArgumentError\n@n = 3\nend\n@n = 0" => :ok,
    "begin\n@n = 6 / @n\nrescue ZeroDivisionError\n@n = 1\nend\n@n %= 4" => :ok,
    "@n = (6 / @n rescue 2) % 4" => :ok,
    "@n = 6 / @n" => :error,
    "begin\n@n = 6 / @n\nrescue KeyError\n@n = 1\nend" => :error,
    "begin\n@n = @o + 1\nrescue NoMethodError\n@n = 0\nend" => :ok,
    "begin\n@n = 1 + @o\nrescue TypeError\n@n = 0\nend" => :ok,
    "begin\n@n = @h.fetch(:q)\nrescue KeyError\n@h[:q] = 1\nelse\n@h.delete(:q)\nend" => :ok,
    "begin\nreturn if @n == 1\n@n = 1\nensure\n@a = [@n]\nend" => :ok,
    "x = 0\nbegin\nx = 2\ncheck(1)\nrescue Closed\n@n = x\nend" => :ok,
    "tries = 0\nbegin\ntries += 1\ncheck(1) if tries < 3\n@n = tries\nrescue Closed\nretry\nend" => :ok,
    "tries = 0\nbegin\ntries += 1\ncheck(1)\nrescue Closed\nretry if tries < 2\n@n = tries\nensure\n@a = []\nend" => :ok,
    "begin\nbegin\ncheck(1)\nrescue Closed => e\n@n = 1\nraise\nend\nrescue StandardError\n@n += 1\nend" => :ok,
    "begin\nbegin\ncheck(1)\nensure\n@n = 2\nend\nrescue Broken\n@n += 1\nend" => :ok,
    "begin\nraise ArgumentError, \"bad\"\nrescue Closed, ArgumentError => e\n@w = e.message\nend" => :ok,
    "@a.each do |x|\nbegin\ncheck(x)\n@n = x\nrescue Closed\nnext\nend\nend" => :ok,
    "while @n < 3\nbegin\n@n += 1\nbreak if @n == 2\nensure\n@w = \"x\"\nend\nend" => :ok
  }.freeze

  def test_loops_and_exceptions_match_ruby
    BODIES.each do |body, status|
      code = <<~RUBY
        class A
          class Broken < StandardError; end
          Closed = Class.new(Broken)
          def initialize
            @n = 0
            @a = []
            @h = {}
            @o = nil
            @w = ""
          end
          #: (0 | 1 | 2 | 3) -> void
          def add(x)
            return if @a.size > 2
            @a << x
          end
          #: (0 | 1 | 2) -> void
          def set(n) = @n = n
          def flip = @o = @o ? nil : 1
          def go
            #{body}
          end
          def fine? = @a.sum <= 100 && biggest(@a) <= 100
          private
          def check(x)
            raise Closed, "closed" if x == 1
          end
          def biggest(list)
            best = 0
            list.each { |x| best = x if x > best }
            best
          end
        end
      RUBY
      result = Tla::Program.new(code).check(limit: 5000)
      expected, distinct = Oracle.run(code, limit: 5000)
      assert_equal [status, status], [expected, result.status], "#{body}\n#{result.detail} #{result.during}"
      assert_equal distinct, result.distinct, body if status == :ok
    end
  end

  def test_endless_loop_is_an_error
    result = Tla::Program.new("class A\ndef initialize = @n = 0\ndef go\n@n += 1 while @n >= 0\nend\nend").check
    assert_equal [:error, "a loop or a recursion does not end"], [result.status, result.detail]
  end

  def test_unsafe_loops_are_refused
    { "@a.each { |x| @a << x }" => /changes @a while/,
      "while @n < 2\nz = 1\n@n += 1\nend\n@n = z" => /before the loop/,
      "x = @a\nwhile @n < 2\n@n = x.size\n@a << 1\nend" => /changed after/,
      "@s.each { |x| @n = x }" => /order/ }.each do |body, message|
      code = "class A\ndef initialize\n@a = [1]\n@s = Set[1]\n@n = 0\nend\ndef go\n#{body}\nend\nend"
      assert_match message, assert_raises(Tla::Unsupported, body) { Tla::Program.new(code) }.message
    end
  end
end
