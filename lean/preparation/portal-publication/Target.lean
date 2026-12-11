import Mathlib

def wishpool_target_prop : Prop :=
  let A : Set ℕ := {n | 2 ≤ n ∧ n ∣ (Finset.Icc 1 n).sum Nat.fib}
  ∀ m : ℕ, 5 ≤ m → Odd m → Nat.fib m ∉ A
