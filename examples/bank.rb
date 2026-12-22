class Bank
  def initialize
    @balances = { alice: 2, bob: 2 }
  end

  #: (:alice | :bob, :alice | :bob, 1 | 2) -> void
  def transfer(from, to, amount)
    return if @balances[from] < amount

    @balances[from] -= amount
    @balances[to] += amount
  end

  def no_overdraft? = @balances.values.all? { |balance| balance >= 0 }
end
