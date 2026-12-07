theorem comm_example (a b : Nat) : a + b = b + a := by omega
theorem small : 2 + 3 = 5 := by decide
theorem extra : 10 * 10 = 100 := by native_decide
