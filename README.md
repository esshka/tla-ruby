# tla-ruby

Find bugs in Ruby code with [TLA+](https://github.com/tlaplus/tlaplus).

tla-ruby translates a Ruby class to a TLA+ module. Then it tries each action, with each argument, from each state. If a claim is false, it shows the shortest list of calls that breaks it. The checker is written in Ruby, so you do not need Java.

## Example

```ruby
# counter.rb
@count = 0

def increment
  @count += 1
end

def small? = @count < 3
```

```
$ exe/tla examples/counter.rb
FAIL. small? (examples/counter.rb:7) is false after these steps:

1. start
   @count = 0

2. increment  examples/counter.rb:3
   @count = 1
...
```

`examples/deposit.rb` has a race condition: two clients read and write one balance, and a deposit is lost.
`examples/worker.rb` has a loop and a `rescue`, and it loses a job.

## How to write a model

| Ruby                                            | Meaning                                      |
| ----------------------------------------------- | -------------------------------------------- |
| `@name`                                         | State.                                       |
| `initialize`, or top-level code                 | The first state.                             |
| Public method that changes state                | An action.                                   |
| Public method with a `?` name and no parameters | An invariant. It must be true in each state. |
| Private method                                  | A helper.                                    |

If your class has `?` methods that are not rules, such as `verified?`, put `# @invariant` above the methods that are rules. Then only those methods are invariants.

A call that returns and changes nothing is not a step. So an early `return` says when an action can run.

Put one class in a file, or use no class. An action with parameters needs an [RBS](https://github.com/ruby/rbs) comment:

```ruby
# @rbs! type client = :alice | :bob

#: (client, 1 | 2) -> void
def deposit(client, amount)
```

| Type                           | Values                       |
| ------------------------------ | ---------------------------- |
| `:a \| :b`, `1 \| 2`           | Each literal                 |
| `bool`                         | `true`, `false`              |
| `Integer`                      | -3 to 3                      |
| `String`                       | `""`, `"a"`, `"b"`           |
| `Array[T]`                     | Each array with 0 to 3 items |
| `Set[T]`, `Hash[K, V]`         | Each subset, each hash       |
| `[A, B]`, `{ on: bool }`, `T?` | Each combination             |

A pass is only for these values.

## Commands

```
tla FILE.rb                    check a Ruby file
tla FILE.rb --tla              print the TLA+ module
tla FILE.rb --out DIR          also write the .tla and .cfg files, for use with TLC
tla FILE.rb --all              do not stop at the first broken invariant
tla FILE.rb --json             print the result as JSON
tla FILE.rb --deadlock         fail if a state has no next step
tla FILE.rb --max-states N     stop after N states
tla FILE.tla                   check a TLA+ spec. It reads FILE.cfg
```

Exit status: 0 no error, 12 invariant is false, 11 deadlock, 75 runtime error such as a call on `nil`, 2 stopped before the end, 1 bad input.

If an action never runs, the tool prints a note. The check says nothing about that action, so correct the model.

## Use with an AI agent

`skills/tla-ruby/SKILL.md` tells an agent how to make a model from existing code, how to test the model, and how to repeat a finding on the real code.

## Limits

- Ruby: no recursion, no floats, no superclass, no `each` on a hash or a set. The tool stops with the line number if it cannot translate something. It does not skip it.
- An exception that your code raises with `raise`, and does not rescue, ends the action. It is not an error. In an invariant it is an error.
- `rescue` can catch your own exceptions, a call on `nil`, a `nil` operand, a division by zero, and `fetch` without the key. Other Ruby errors stop the check, also inside a `rescue`.
- One call of an action is one step, with all its loops. Use more actions to show that other code can run in between.
- A loop that does not end is an error. A loop with some thousands of rounds can also give that error.
- The tool refuses code that keeps one array, hash or set in two variables. Use `.dup`.
- The order of the items in a hash or a set is not in the model.
- TLA+: no temporal properties (`<>`, `~>`), no `INSTANCE`, no function definitions `f[x \in S] ==`, no symmetry. Fairness is ignored.
- There is no proof system (TLAPM).

## Development

```
bundle install
ruby test/test_tla.rb
ruby test/test_loops.rb
FUZZ_SEED=7 FUZZ_RUNS=1500 ruby test/test_tla.rb -n /random/
```

The tests run the real Ruby code of each model through all its states, and compare the result with the TLA+ check. The random test does this for generated programs.
