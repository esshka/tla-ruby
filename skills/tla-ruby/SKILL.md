---
name: tla-ruby
description: Find race conditions and broken rules in existing Ruby or Rails code with the tla-ruby model checker. Make a small model of a class, check each order of its steps, and repeat each finding on the real code. Use when the user asks to verify, model check or prove Ruby code, asks "can this race", "can this run two times", "is this lock correct", or asks to check a class with statuses, retries, counters, locks, threads or background jobs.
---

# tla-ruby

You write a small model of the code. The tool tries each order of its steps and shows the shortest path to a broken rule. The tool is exact about the model. The model can be wrong, so most of this skill is about how to test the model.

Do not change the code of the project unless the user asks. Put models and scripts in a temporary folder.

## 1. Select the target

Good: status fields, counters, attempt limits, locks, threads, jobs that can run two times, "claim then process", caches.
Bad: reports, PDFs, serializers, queries, text. Tell the user that normal tests are better there.

Read the full class, each caller, and each object that shares its state. Find out what runs at the same time: threads, workers, web requests, callbacks, timers. Write this down first. Most mistakes come from here.

While you read, write down each suspicious thing, also if it is not about order: a comparison of different types, an error class that no `rescue` lists, a `rescue` that continues and then deletes or marks as done. A model cannot show these. Test them directly in section 6.

Questions that find many errors:
- Who clears this flag? Can it delete the signal of another thread?
- What if a line between "take the flag or lock" and `begin ... ensure` raises?
- What occurs with work that is posted or waiting at the time of close or cancel? What if the pool or queue refuses the work?
- What does the caller do in its `rescue`, after the lock is free?
- What if the process is killed between two steps, and the job runs again?

## 2. Write the rules before the model

Get the rules from comments, specs, validations and names. For each rule, note the source (`file:line`) or write "my guess". Do not take a rule from what the code does now, because then the check can only pass.

Look for these rules:
- Two things never happen together, or something happens at most one time.
- After X, Y never happens (after close, cancel, delete).
- The newest request wins. No update is lost.
- A flag or signal is not cleared before its reader sees it.

## 3. Write the model

Make several small models, one for each shared state or question. Each model is one class. Instance variables are state. Public methods that change state are steps. Private methods are helpers.

```ruby
# Model of Import#claim and Import#finish (app/models/import.rb)
class ImportModel
  def initialize
    @status = :pending
    @seen = [nil, nil]      # what each worker read
    @runs = 0
  end

  # Import#claim, line 20: SELECT without a lock
  #: (0 | 1) -> void
  def read(worker)
    return unless @seen[worker].nil?
    @seen[worker] = @status
  end

  # Import#claim, line 21: UPDATE
  #: (0 | 1) -> void
  def claim(worker)
    return unless @seen[worker] == :pending
    @seen[worker] = :claimed
    @status = :processing
    @runs += 1
  end

  # @invariant
  def runs_once? = @runs <= 1
end
```

**A step is what no other thread can interrupt.** This is the most important decision:
- One `synchronize` or `with_lock` block is one step. Two blocks are two steps.
- `ConditionVariable#wait` ends a step. The code after it is a different step, and it runs only when the condition is true. Any waiting thread can wake first.
- A read and a later write without a lock are two steps.
- One SQL statement is one step. A transaction alone does not stop other transactions from reading the old data.
- `pool.post`, `perform_later` and timers only put work in a list. The work starts in a later step, or after everything else.
- A loaded ActiveRecord object keeps old values. `load -> HTTP call -> update!(n: n + 1)` is three steps with `@loaded[job]`.
- A worker that dies is a step (`die`) that can run between two steps. Then the queue runs the job again.
- A timeout is a step that can run at any time, also while the slow owner still works.
- An exception is a result of a step. Go through `rescue`, `ensure` and the caller as the code does.
- A thread that waits, or a job in a queue, needs its own state, such as `:posted`, `:waiting`, `:running`, `:done`.

**What to put for real code:**

| Code | Model |
|---|---|
| logs, metrics, notifications | remove |
| attributes | `@status`, `@attempt` |
| an external call | a `bool` parameter for success, and one step before and one after the call |
| `update!` | an assignment |
| a unique index | a check in the step. A violation is an exception. Read the `WHERE` of the index |
| `update_all`, `delete_all` | one step for all rows that match. One violation cancels it for all rows |
| `FOR UPDATE SKIP LOCKED` | the step takes only rows that no other worker has |
| a deleted row | keep its place empty. Do not use its index for a new row |
| ids, texts, times | 2 or 3 literals, or a flag such as `@expired` |
| a list of records or threads | an array with 2 or 3 items. Use an index as the parameter |

Use 3 workers or requests at least one time. Some errors need a third one.

To check "after X, Y never happens", keep a flag that a step sets when the bad thing happens, and make the invariant `!@flag`. Make the flag in the step itself, not in a guard, because a guard hides the error.

Write above each step which method and line it comes from. Keep a list of what you removed and what you assumed.

**Language limits:**
- A step with parameters needs a type comment: `#: (0 | 1, bool) -> void`. Values: literals with `|`, `bool`, `Integer` (-3 to 3), `Array[T]`, `Set[T]`, `{ on: bool }`, `T?`.
- Without `# @invariant`, each public method with `?` and no parameters is an invariant. With it, only the marked methods are.
- Arrays: `[]`, `[]=`, `<<`, `push`, `pop`, `shift`, `unshift`, `delete`, `size`, `count`, `include?`, `index`, `find`, `select`, `reject`, `map`, `any?`, `all?`, `none?`, `sum`, `min`, `max`, `first`, `last`, `uniq`, `+`, `-`, `each`. Hashes: `[]`, `[]=`, `fetch`, `key?`, `delete`, `merge`, `keys`, `values`, `select`, `transform_values`. Also `while`, `case`, `rescue`, `ensure`.
- "At some time X occurs" cannot be checked. Write "if no work is left, the result is correct".
- Not supported: recursion, floats, regular expressions, string interpolation, superclasses, `self.` methods, `each` on a hash or a set, `def self.x`.
- Do not mix symbols and strings in one variable. Copy arrays and hashes with `.dup` before you store them two times.
- Keep counters small, or the search does not end: `return if @n >= 3`.

## 4. Check

```
tla model.rb --all --json   # all broken rules in one run
tla model.rb --deadlock     # also fail if nothing can run
```

If the gem is not installed, run `exe/tla` from the tla-ruby repository with its full path. The tool needs Ruby 3.2 or later with the `prism` and `rbs` gems. In a project with a different `.ruby-version`, set the version, for example `RBENV_VERSION=3.2.2`.

| `status` | Meaning |
|---|---|
| `ok` | no broken rule in this model |
| `invariant` | rules are broken. Read `broken` |
| `error` | the model fails, for example a call on `nil` |
| `limit` | the search did not end. Use smaller values |
| `deadlock` | nothing can run. This is correct if all work is done |
| `bad_input` | unsupported code. Read `message` and write that part in a simpler way |

The tool shows one path for each rule, the shortest one. A second, more important path can break the same rule. So put the correction for the first path in the model and run again, until the rule passes.

A finished model is also a deadlock. To find a thread that hangs, write a rule: "if the flag is set, some thread can still clear it".

## 5. Test the model

Do this before you trust `ok`:
1. Read `steps_run` and `checked`. A step with 0 runs in a `complete` search cannot occur in the model.
2. Break the model on purpose: remove a lock or a guard that the rule needs. The check must fail. If it stays `ok`, the rule or the model is empty.
3. Add an invariant that says a good end state is never reached, such as `def never_done? = @status != :done`. It must fail.
4. Compare each step with the source again, line by line.
5. Put each correction that you propose in the model. All rules must pass. If not, the correction is not sufficient.

## 6. Repeat each finding on the real code

A broken rule in the model is only a suspicion. Make the same order of steps with the real class:
- Load the real file in a small script. Replace the network, the database and the logger with fakes. Do not copy the code under test.
- Control the order with `Queue#pop` as a gate in the fake. Do not depend on `sleep` alone.
- Include one normal scenario that must work, to show that the script is correct.
- Put a `Timeout` around it.
- Use the library versions from `Gemfile.lock`, and the real library object if possible. Fake only the layer below it.
- For threads: use the main thread as the reactor. To know that a thread waits on a `ConditionVariable`, wait for a log line that it writes inside the lock, then take the same lock.
- For Rails jobs, threads are not necessary. Run job B inside the fake HTTP call of job A. To simulate a killed worker, call only the first private methods with `send`.
- For ActiveRecord, sqlite3 `:memory:` with the same columns and indexes is sufficient for unique indexes, upsert and stale objects. It does not show `SKIP LOCKED`, arrays or isolation. Tell the user that it was not PostgreSQL.
- Tell which orders you forced. A forced order shows that the error is possible, not that it is frequent.
- Never use a production service or database.

If it does not repeat, the model is wrong. Correct the model and go back to step 4. If you cannot run the real code, tell the user that the finding is not confirmed.

## 7. Report

Use simple words. For each finding:
- what goes wrong for the user of the product, in one sentence
- the shortest path, with `file:line` for each step
- confirmed on the real code, or only in the model
- the smallest correction, as a proposal

Then always tell:
- which rules passed, and which rules are your guess
- the limits: how many threads and values
- what you removed and assumed

Never write "the code is correct". Write "no error in this model with these limits".
