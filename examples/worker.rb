# A worker takes jobs from a queue. A job that fails goes back, for two tries in total.
# The bug: a job that fails for the last time is lost.
class Worker
  class Crash < StandardError; end

  def initialize
    @queue = [:mail, :report]
    @tries = { mail: 0, report: 0 }
    @done = []
    @failed = []
  end

  #: (bool) -> void
  def drain(crash)
    while (job = @queue.shift)
      begin
        run(job, crash)
        @done << job
      rescue Crash
        @queue << job if @tries[job] < 2
      end
    end
  end

  def no_job_lost? = @queue.size + @done.size + @failed.size == 2

  private

  def run(job, crash)
    @tries[job] += 1
    raise Crash if crash
  end
end
