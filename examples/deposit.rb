# Two clients read a balance and then write it back. One deposit can be lost.
# @rbs! type client = :alice | :bob
class Deposit
  CLIENTS = %i[alice bob].freeze

  def initialize
    @balance = 0
    @seen = {}
    @done = Set.new
  end

  #: (client) -> void
  def read(client)
    return if @done.include?(client) || @seen.key?(client)

    @seen[client] = @balance
  end

  #: (client) -> void
  def write(client)
    value = @seen.delete(client)
    return if value.nil?

    @balance = value + 1
    @done << client
  end

  def counts_every_deposit? = !CLIENTS.all? { |client| @done.include?(client) } || @balance == 2
end
