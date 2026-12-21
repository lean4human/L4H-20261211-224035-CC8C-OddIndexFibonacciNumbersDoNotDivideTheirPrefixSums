import Target

/-- Compute consecutive Fibonacci residues by reading the bits of the index. -/
private def fibResiduePair (q : ℕ) : ℕ → ZMod q × ZMod q :=
  Nat.binaryRec (0, 1) fun bit _ (a, b) =>
    let even := a * (2 * b - a)
    let odd := b ^ 2 + a ^ 2
    if bit then (odd, b * (2 * a + b)) else (even, odd)

private theorem fibResiduePair_spec (q t : ℕ) :
    fibResiduePair q t = (↑(Nat.fib t), ↑(Nat.fib (t + 1))) := by
  refine Nat.binaryRec ?_ ?_ t
  · simp [fibResiduePair]
  · rintro (_ | _) j ih
    · have h : Nat.fib j ≤ 2 * Nat.fib (j + 1) :=
        Nat.fib_le_fib_succ.trans (by omega)
      rw [fibResiduePair, Nat.binaryRec_eq _ _ (by simp)]
      change ((fibResiduePair q j).1 * (2 * (fibResiduePair q j).2 -
          (fibResiduePair q j).1), (fibResiduePair q j).2 ^ 2 + (fibResiduePair q j).1 ^ 2) = _
      rw [ih]
      simp [Nat.bit, Nat.fib_two_mul, Nat.fib_two_mul_add_one, Nat.cast_sub h]
    · rw [fibResiduePair, Nat.binaryRec_eq _ _ (by simp)]
      change ((fibResiduePair q j).2 ^ 2 + (fibResiduePair q j).1 ^ 2,
        (fibResiduePair q j).2 * (2 * (fibResiduePair q j).1 + (fibResiduePair q j).2)) = _
      rw [ih]
      simp [Nat.bit, Nat.fib_two_mul_add_one, Nat.fib_two_mul_add_two, add_assoc]

private theorem fibPrefixSum (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, Nat.fib i) + 1 = Nat.fib (n + 2) := by
  rw [Nat.fib_succ_eq_succ_sum (n + 1), Nat.range_succ_eq_Icc_zero]
  apply congrArg (· + 1)
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le i, (Finset.mem_Icc.mp hi).2⟩
  · intro i hi hi'
    have h : i = 0 := by
      by_contra h
      exact hi' (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hi).2⟩)
    simp [h]

private theorem fibResidueAdd {q t : ℕ} (ht : (Nat.fib t : ZMod q) = 0) (n : ℕ) :
    (Nat.fib (t + n) : ZMod q) = (Nat.fib (t + 1) : ZMod q) * (Nat.fib n : ZMod q) := by
  cases n with
  | zero => simpa using ht
  | succ n =>
    change (Nat.fib (t + n + 1) : ZMod q) =
      (Nat.fib (t + 1) : ZMod q) * (Nat.fib (n + 1) : ZMod q)
    rw [Nat.fib_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ht, zero_mul, zero_add]

/-- The squared Cassini expression is invariant under one Fibonacci step. -/
private theorem fibCassiniSquared (q t : ℕ) :
    ((Nat.fib (t + 1) : ZMod q) ^ 2 -
      (Nat.fib (t + 1) : ZMod q) * (Nat.fib t : ZMod q) - (Nat.fib t : ZMod q) ^ 2) ^ 2 = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    change ((Nat.fib (t + 2) : ZMod q) ^ 2 -
      (Nat.fib (t + 2) : ZMod q) * (Nat.fib (t + 1) : ZMod q) -
        (Nat.fib (t + 1) : ZMod q) ^ 2) ^ 2 = 1
    rw [Nat.fib_add_two, Nat.cast_add]
    linear_combination ih

/-- Four shifts by t cancel the scalar multiplier modulo F_t. -/
private theorem fibResiduePeriod (t : ℕ) :
    Function.Periodic (fun n => (Nat.fib n : ZMod (Nat.fib t))) (4 * t) := by
  have ht : (Nat.fib t : ZMod (Nat.fib t)) = 0 := ZMod.natCast_self _
  have hfour : (Nat.fib (t + 1) : ZMod (Nat.fib t)) ^ 4 = 1 := by
    have hsq : ((Nat.fib (t + 1) : ZMod (Nat.fib t)) ^ 2) ^ 2 = 1 := by
      simpa [ht] using fibCassiniSquared (Nat.fib t) t
    rw [← pow_mul] at hsq
    exact hsq
  intro n
  change (Nat.fib (n + 4 * t) : ZMod (Nat.fib t)) = (Nat.fib n : ZMod (Nat.fib t))
  rw [show n + 4 * t = t + (t + (t + (t + n))) by omega]
  rw [fibResidueAdd ht (t + (t + (t + n))), fibResidueAdd ht (t + (t + n)),
    fibResidueAdd ht (t + n), fibResidueAdd ht n]
  calc
    _ = (Nat.fib (t + 1) : ZMod (Nat.fib t)) ^ 4 * (Nat.fib n : ZMod (Nat.fib t)) := by ring
    _ = _ := by rw [hfour, one_mul]

private theorem fibDvdPrefixSum {t : ℕ} (h : 4 * t ∣ Nat.fib t + 3) :
    Nat.fib t ∣ ∑ i ∈ Finset.Icc 1 (Nat.fib t), Nat.fib i := by
  let n := Nat.fib t
  obtain ⟨k, hk⟩ := h
  have hk' : n + 3 = k * (4 * t) := hk.trans (Nat.mul_comm _ _)
  have hperiod := (fibResiduePeriod t).nat_mul k
  have hzero : (Nat.fib (n + 3) : ZMod n) = 0 := by
    rw [hk']
    simpa using hperiod 0
  have hone : (Nat.fib (n + 4) : ZMod n) = 1 := by
    rw [show n + 4 = 1 + k * (4 * t) by omega]
    simpa using hperiod 1
  have hrec := congrArg (fun a : ℕ => (a : ZMod n)) (Nat.fib_add_two (n := n + 2))
  change (Nat.fib (n + 4) : ZMod n) = (↑(Nat.fib (n + 2) + Nat.fib (n + 3))) at hrec
  rw [hone, Nat.cast_add, hzero, add_zero] at hrec
  have hsum := congrArg (fun a : ℕ => (a : ZMod n)) (fibPrefixSum n)
  rw [Nat.cast_add, Nat.cast_one, ← hrec, add_eq_right] at hsum
  exact (ZMod.natCast_eq_zero_iff _ _).mp hsum

private theorem fibMultipleOfResidue (t : ℕ)
    (h : (fibResiduePair (4 * t) t).1 + 3 = 0) : 4 * t ∣ Nat.fib t + 3 := by
  have hfst : (fibResiduePair (4 * t) t).1 = (Nat.fib t : ZMod (4 * t)) :=
    congrArg Prod.fst (fibResiduePair_spec (4 * t) t)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa only [hfst, Nat.cast_add, Nat.cast_ofNat] using h

/-- The first witness in Is it solved? report iis:2611.00268. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  let t := 11722668338515531
  have hlarge : 5 ≤ t := by decide
  have hodd : Odd t := ⟨5861334169257765, by decide⟩
  have hresidue : (fibResiduePair (4 * t) t).1 + 3 = 0 := by decide +kernel
  have hsize : 2 ≤ Nat.fib t := (show 2 ≤ Nat.fib 5 by decide).trans (Nat.fib_mono hlarge)
  exact h t hlarge hodd ⟨hsize, fibDvdPrefixSum (fibMultipleOfResidue t hresidue)⟩
