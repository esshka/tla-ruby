# frozen_string_literal: true

require "minitest/autorun"
require "tempfile"
require "tmpdir"
require_relative "oracle"
require_relative "../lib/tla/cli"

class TestTla < Minitest::Test
  def check_tla(source, cfg)
    spec = Tla::Parser.parse(source)
    Tla::Checker.new(spec, Tla::Config.parse(cfg, spec)).run
  end

  # The counts are the ones that TLC prints for these specs.
  def test_specs_with_known_tlc_counts
    { "DieHard" => [97, 16, 8], "TwoPhase" => [1146, 288, 11] }.each do |name, counts|
      file = File.join(__dir__, "specs", name)
      result = check_tla(File.read("#{file}.tla"), File.read("#{file}.cfg"))
      assert_equal [:ok, *counts], [result.status, result.generated, result.distinct, result.depth], name
    end
  end

  def test_die_hard_solution_is_shortest
    source = File.read(File.join(__dir__, "specs/DieHard.tla")).sub("Spec ==", "NotSolved == big # 4\nSpec ==")
    result = check_tla(source, "SPECIFICATION Spec\nINVARIANT NotSolved")
    assert_equal [:invariant, 7], [result.status, result.trace.size]
  end

  EXPRESSIONS = <<~'RUBY'.lines.map(&:strip).reject(&:empty?)
    7 / 2
    -7 / 2
    -7 % 3
    2**5 - 3 - 1
    10 - (3 - 1)
    -5.abs + 5.clamp(1, 3) + 0.clamp(1, 3)
    3.between?(1, 3) && 4.even? && !4.odd?
    @a
    @a[0] + @a[-1]
    [@a[9], @a[-9], @a.first, @a.last]
    @a.size + @a.count(3) + @a.count { |x| x > 1 }
    @a.map { |x| x * 2 }
    @a.map(&:succ).select(&:even?)
    @a.reject { |x| x == 3 }
    @a.find { |x| x > 1 }
    @a.find { |x| x > 100 }
    @a.index { |x| x == 2 }
    @a.index { |x| x == 200 }
    [@a.index(2), @a.find_index(3), @a.index(77)]
    @a.sum + @a.sum { |x| x + 1 }
    [@a.min, @a.max, [].min]
    @a.any? { |x| x > 3 } || @a.none? { |x| x > 4 }
    @a + [7]
    @a - [3]
    @a.reverse.take(2) + @a.drop(3) + @a.first(1)
    @a.uniq.size
    @a.include?(2) && !@a.include?(9)
    [1, nil, 2].compact
    [nil].any?
    [nil, 1].any?
    @a.to_set == Set[1, 2, 3]
    Set.new(@a).size
    (@s | Set[9]).size + (@s & Set[1]).size + (@s - Set[1]).size
    @s.subset?(Set[1, 2, 5]) && Set[1] <= @s && !@s.include?(7)
    @s.select { |x| x > 1 }.to_set == Set[2]
    @s.reject { |x| x > 1 }.sum + @s.map { |x| x + 1 }.sum + @h.map { |k, v| v }.sum
    @s.sum + @s.max
    @h[:x] + @h[:y]
    @h[:nothing]
    @h
    @h.size + @h.values.sum
    @h.key?(:x) && !@h.key?(:z) && @h.value?(2) && @h.keys.include?(:y)
    @h.select { |k, v| v > 1 }
    @h.reject { |k, v| k == :x }
    @h.merge({ z: 3, x: 5 })
    @h.merge({ x: 5 })
    @h.transform_values { |v| v + 1 }
    @h.any? { |k, v| k == :x && v == 1 }
    @h.count { |k, v| v > 0 }
    @h.sum { |k, v| v }
    @h.fetch(:x) + @h.fetch(:q, 40)
    @h.values.max
    @i[5]
    @i[1] + @i[2]
    @d[:none] + 1
    @m[:list][1] + @m[:n]
    @m[:name]
    @q[0][1]
    @q.map { |name, n| n }
    @n&.succ
    @n || 5
    @n.nil? ? 1 : 2
    (@n && @n > 1) || @a.empty?
    !@n
    @f ? 1 : 2
    @w == "abc" && @w != "abd" && @w.size == 3
    @w + "d"
    :ab.to_s + @w.to_s == "ababc"
    :a == "a"
    @y == :a
    (1..3).include?(2) && !(1...3).include?(3)
    (1..4).sum
    case @y when :b then 1 when :a, :c then 2 else 3 end
    case 5 when 1..3 then 1 when 4..6 then 2 end
    if @a.size > 3 then 1 elsif @a.size > 2 then 2 else 3 end
    [1, 2] == [1, 2] && [1, 2] != [2, 1]
    [@s.empty?, {}.empty?, [].empty?, @h.empty?]
    Array.new(2, 0)
    twice(3) + twice(@a[1])
    sign(-4) + sign(0) + sign(9)
    LIMITS.sum + LIMITS[1]
    keyed(1, by: 5) + keyed(1)
    @a.all? { |x| x.positive? } and not @a.empty?
  RUBY

  FIXTURE = <<~RUBY
    class Fixture
      LIMITS = [4, 5].freeze
      attr_reader :result
      def initialize
        @a = [1, 2, 3, 2]
        @s = Set[1, 2]
        @h = { x: 1, y: 2 }
        @i = { 1 => 10, 2 => 20 }
        @d = Hash.new(0)
        @m = { list: [5, 6], n: 7, name: "bob" }
        @q = [["x", 1], ["y", 2]]
        @n = nil
        @f = false
        @w = "abc"
        @y = :a
        @done = false
      end
      def finish = @done = true
      %s
      private
      def twice(n) = n * 2
      def sign(n)
        return -1 if n < 0
        return 0 if n.zero?
        1
      end
      def keyed(n, by: 2) = n * by
    end
  RUBY

  # Ruby computes the value of each expression. The model then checks that the translation has the same value.
  def test_expressions_have_the_ruby_value
    ruby = Module.new.tap { |m| m.module_eval(format(FIXTURE, "")) }.const_get(:Fixture).new
    methods = EXPRESSIONS.each_with_index.map do |code, i|
      value = ruby.instance_eval(code)
      "def e#{i}? = (#{code.include?(' and ') ? "(#{code})" : code}) == (#{value.inspect.gsub('#<Set: {', 'Set[').gsub('}>', ']')})"
    end
    methods.each_with_index do |method, i|
      result = Tla::Program.new(format(FIXTURE, method)).check
      assert_equal :ok, result.status, "#{EXPRESSIONS[i]}\n#{method}\n#{result.detail}"
    end
  end

  def test_unsupported_expression_is_an_error
    error = assert_raises(Tla::Unsupported) { Tla::Program.new(format(FIXTURE, "def bad? = @a.each_index.nil?")) }
    assert_match(/each_index.*Array/, error.message)
  end

  def assert_same_as_ruby(code, limit: 3000)
    result = Tla::Program.new(code).check(limit: limit)
    status, distinct = Oracle.run(code, limit: limit)
    assert_equal status, result.status, "#{code}\n#{result.detail} #{result.during}"
    assert_equal distinct, result.distinct, code if status == :ok
    status
  end

  def test_examples_match_ruby
    results = Dir[File.join(__dir__, "../examples/*.rb")].sort.to_h do |file|
      code = File.read(file)
      code = "class Counter\ndef initialize\n#{code.sub("\n\n", "\nend\n\n")}end" unless code.include?("class ")
      [File.basename(file, ".rb"), assert_same_as_ruby(code)]
    end
    assert_equal :ok, results["bank"]
    assert_equal :invariant, results["counter"]
    assert_equal :invariant, results["deposit"]
  end

  def test_control_flow_matches_ruby
    assert_equal :ok, assert_same_as_ruby(<<~RUBY)
      class Jobs
        IDS = [1, 2].freeze
        #: (1 | 2) -> void
        def initialize(slots)
          @slots = slots
          @queue = []
          @running = {}
          @finished = 0
          @last = nil
        end

        #: (:a | :b, bool) -> void
        def push(name, urgent)
          return if @queue.size >= 2 || @running.key?(name)
          if urgent
            @queue.unshift(name)
          else
            @queue << name
          end
        end

        def start
          return if @running.size == @slots
          name = @queue.shift or return
          @running[name] ||= 0
          @last = name
        end

        #: (:a | :b) -> void
        def tick(name)
          left = @running[name]
          return unless left
          case left
          when 0, 1 then @running[name] += 1
          else
            @running.delete(name)
            @finished = (@finished + 1) % 3
          end
        end

        def shake
          IDS.each do |i|
            next if i == 1
            @finished = i if @finished.zero?
          end
        end

        def within_slots? = @running.size <= @slots
        def last_known? = @last.nil? || %i[a b].include?(@last)
      end
    RUBY
  end

  def test_nil_error_is_found
    code = <<~RUBY
      class A
        def initialize = @users = [{ id: 1, n: 0 }]
        def remove = @users = []
        #: (1 | 2) -> void
        def rename(id)
          user = @users.find { |u| u[:id] == id }
          @users = [{ id: id, n: user[:n] }]
        end
      end
    RUBY
    assert_equal :error, assert_same_as_ruby(code)
    assert_equal ["rename", [2]], Tla::Program.new(code).check.during
  end

  def test_invariant_comment_selects_the_rules
    code = <<~RUBY
      class A
        def initialize = @on = false
        def flip = @on = !@on
        def on? = @on
        def label = "is " + on?.inspect
        # @invariant
        def known? = [true, false].include?(@on)
      end
    RUBY
    program = Tla::Program.new(code)
    assert_equal ["known"], program.model.invariants.keys
    assert_match(/not checked.*on\?, label/, program.model.notes.first)
    assert_equal :ok, program.check.status
  end

  def test_deadlock
    code = "class A\ndef initialize = @n = 0\ndef go\nreturn if @n == 2\n@n += 1\nend\ndef same = @n = @n + 0\nend"
    assert_equal :ok, Tla::Program.new(code).check.status
    assert_equal [:deadlock, 3], Tla::Program.new(code).check(deadlock: true).then { |r| [r.status, r.trace.size] }
  end

  # Ruby shares objects and TLA+ does not, so the translator must refuse each of these.
  def test_shared_objects_are_refused
    {
      "@b = @a" => /dup/,
      "x = @a\nx << 1" => /shares/,
      "x = @a\n@a << 1\n@n = x.size" => /changed after/,
      "x = [1]\n@a = x\nx << 2" => /shares/,
      "x = [1]\ny = x\ny << 2\n@n = x.size" => /shares/,
      "@c = [@a]" => /dup/,
      "@c = @r.dup\n@r[0][:k] = 1" => /inner object/
    }.each do |body, message|
      code = "class A\ndef initialize\n@a = []\n@b = []\n@c = []\n@r = [{ k: 0 }]\n@n = 0\nend\ndef go\n#{body}\nend\nend"
      error = assert_raises(Tla::Unsupported, body) { Tla::Program.new(code) }
      assert_match message, error.message, body
    end
  end

  def test_errors_name_the_line
    { "class A\ndef initialize = @n = 0\ndef go(x) = @n = x\nend" => [3, /needs parameter types/],
      "class A\ndef initialize = @n = 0\ndef go\n@n = 1.5\nend\nend" => [4, /float/],
      "class A\ndef initialize = @n = 0\ndef go = @n = \"x\"\nend" => [nil, /Integer or String/],
      "class A\ndef initialize = @n = 0\ndef go = @n = 1\ndef ok?\n@n = 2\ntrue\nend\nend" => [4, /only read/] }.each do |code, (line, message)|
      error = assert_raises(Tla::Unsupported, code) { Tla::Program.new(code) }
      assert_match message, error.message
      assert_equal line, error.line if line
    end
  end

  def test_command_line
    Dir.mktmpdir do |dir|
      out, = capture_io { assert_equal 12, Tla::CLI.run([File.join(__dir__, "../examples/deposit.rb"), "--out", dir]) }
      assert_match(/counts_every_deposit\? .* is false/, out)
      # The written files give the same result as the Ruby file.
      out, = capture_io { assert_equal 12, Tla::CLI.run([File.join(dir, "Deposit.tla")]) }
      assert_match(/counts_every_deposit is false/, out)
    end
    capture_io { assert_equal 1, Tla::CLI.run(["missing.rb"]) }
  end

  def test_json_output
    out, = capture_io { assert_equal 12, Tla::CLI.run([File.join(__dir__, "../examples/deposit.rb"), "--json"]) }
    result = JSON.parse(out)
    broken = result["broken"].first
    assert_equal ["invariant", "counts_every_deposit?", 28], [result["status"], *broken.values_at("invariant", "line")]
    assert_equal ["write(:bob)", 20, "1"], broken["trace"].last.then { |s| [s["step"], s["line"], s["state"]["@balance"]] }
    assert_equal ["read", "write"], result["steps_run"].keys
    out, = capture_io { assert_equal 1, Tla::CLI.run(["missing.rb", "--json"]) }
    assert_equal "bad_input", JSON.parse(out)["status"]
  end

  def test_all_broken_invariants_in_one_run
    code = "class A\ndef initialize = @n = 0\ndef go = @n = (@n + 1) % 4\ndef a? = @n < 3\ndef b? = @n < 9\ndef c? = @n < 2\nend"
    result = Tla::Program.new(code).check(all: true)
    assert_equal({ "a" => 4, "c" => 3 }, result.failures.transform_values(&:size))
    assert_equal [:invariant, true, 4], [result.status, result.complete, result.distinct]
    assert_equal ["c"], Tla::Program.new(code).check.failures.keys
  end

  def test_action_that_never_runs_gives_a_note
    Tempfile.create(["idle", ".rb"]) do |file|
      file.write("@n = 0\ndef go = @n = 1 - @n\ndef never\nreturn if @n < 5\n@n = 9\nend\ndef fine? = @n < 5\n")
      file.close
      out, = capture_io { assert_equal 0, Tla::CLI.run([file.path]) }
      assert_match(/line 3: `never` never ran/, out)
      refute_match(/`go`/, out)
    end
  end

  LINES = [
    "@n = (@n + X) % 4", "@n -= 1 if @n > 0", "return if @n == X", "return unless @a.include?(X)", "@a << X if @a.size < 3",
    "@a.pop", "t = @a.shift\n@n = t || X", "@a = @a.reject { |e| e == X }", "@a.delete(X)", "@a.unshift(@n) if @a.size < 2",
    "@h[:k] = X", "@h[:j] = @n", "@h.delete(:k)", "@h[p] = (@h[p] || 0) + 1 if @h.fetch(p, 0) < 2", "@s << X", "@s.delete(X)",
    "@s = @s.select { |e| e < X }.to_set", "@s.reject! { |e| e == X }", "@n = @h.values.sum % 5", "@h = {} if @s.size > 1", "@a = @a.map { |e| (e + 1) % 3 }",
    "@o = @o ? nil : X", "@o ||= X", "@n = @o if @o", "t = @n\n@n = X\n@a = [t]", "@a, @s = [@n], Set[X]", "bump(X)",
    "raise \"no\" if @n == X", "@n = @a[X] || 0", "@n = pick(@a)", "@n = @o + 1", "@n = @a[0] + X", "@s.clear if @a.empty?",
    "case @n\nwhen 0 then @n = X\nwhen 1, 2 then @a = []\nelse return\nend", "@a[0] = X unless @a.empty?", "@a[X] = 1",
    "[1, 2].each { |i| @s << i if @n == i }", "@a.pop while @a.size > X",
    "@a.each { |e| @n = e if e > @n }", "@a.each { |e| return if e == X\n@s << e }", "X.times { |i| @h[p] = i }", "stop(X)",
    "i = 0\nuntil i >= @n\ni += 1\nnext if i == X\nbreak if @s.include?(i)\n@s << i\nend", "@n = total(@a) % 4",
    "begin\n@n = 4 / @n\nrescue ZeroDivisionError\n@n = X\nend", "@n = (@o + 1 rescue X)",
    "begin\nstop(X)\n@a = []\nrescue Halt => e\n@n = X\nensure\n@s.delete(X)\nend",
    "begin\nstop(@n)\n@n = 1\nrescue Halt\n@n = 0\nretry if @a.include?(X) && @a.pop\nend",
    "t = 0\nwhile t < X\nt += 1\nif t == @n\n@o = t\nelse\n@h.delete(:k)\nend\nend",
    "begin\n@n = @h.fetch(p)\nrescue KeyError, NoMethodError\n@h[p] = X\nreturn\nelse\n@h = {}\nend",
    "if @s.include?(X)\n@n = 0\nelsif @o\n@o = nil\nelse\n@n = 1\nend"
  ].freeze
  CLAIMS = ["@n < 4", "@a.size < 3", "@s.size <= 2 || @n != 3", "@o.nil? || @o < 3", "@a.uniq.size == @a.size", "@h.size < 2 || @n < 3"].freeze

  def random_program(random)
    pick = -> { LINES.sample(random: random).gsub("X") { random.rand(4).to_s } }
    actions = Array.new(3) { |i| "#: (:j | :k) -> void\ndef act#{i}(p)\n#{Array.new(random.rand(1..4)) { pick.() }.join("\n")}\nend" }
    <<~RUBY
      class Fuzz
        class Halt < StandardError; end
        def initialize
          @n = 0
          @a = []
          @h = {}
          @s = Set.new
          @o = nil
        end
        #{actions.join("\n")}
        def claim? = #{CLAIMS.sample(random: random)}
        private
        def bump(by)
          return if @n > 2
          @n += by
        end
        def stop(x)
          raise Halt if x == @n
        end
        def total(list)
          sum = 0
          list.each { |x| sum += x }
          sum
        end
        def pick(list)
          return 0 if list.empty?
          list.first
        end
      end
    RUBY
  end

  def test_random_programs_match_ruby
    random = Random.new(Integer(ENV.fetch("FUZZ_SEED", 1)))
    counts = Hash.new(0)
    Integer(ENV.fetch("FUZZ_RUNS", 150)).times { counts[assert_same_as_ruby(random_program(random), limit: 400)] += 1 }
    assert_operator counts.size, :>=, 3, counts.inspect
    puts counts if ENV["FUZZ_RUNS"]
  end
end
