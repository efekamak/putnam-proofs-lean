import Mathlib

open Nat

-- The answer below is PutnamBench's reference answer, given to the prover.
noncomputable abbrev putnam_2023_a2_solution : ℕ → Set ℝ := fun n => {(1 : ℝ)/(factorial n), -(1 : ℝ)/(factorial n)}
/--
Let $n$ be an even positive integer. Let $p$ be a monic, real polynomial of degree $2n$; that is to say, $p(x) = x^{2n} + a_{2n-1} x^{2n-1} + \cdots + a_1 x + a_0$ for some real coefficients $a_0, \dots, a_{2n-1}$. Suppose that $p(1/k) = k^2$ for all integers $k$ such that $1 \leq |k| \leq n$. Find all other real numbers $x$ for which $p(1/x) = x^2$.
-/
lemma rev_poly (n : ℕ) (p : Polynomial ℝ) (hp : Polynomial.Monic p ∧ p.degree = 2*n) :
    ∃ Q : Polynomial ℝ, Q.Monic ∧ Q.natDegree = 2*n+2 ∧ Q.coeff (2*n+1) = 0 ∧
      Q.eval 0 = -1 ∧ ∀ x : ℝ, x ≠ 0 → Q.eval x = x^(2*n+2) - x^(2*n) * p.eval (1/x) := by
  have hd : p.natDegree = 2*n :=
    Polynomial.natDegree_eq_of_degree_eq_some (by rw [hp.2]; norm_cast)
  have hr : p.reverse.natDegree ≤ 2*n := hd ▸ p.reverse_natDegree_le
  refine ⟨Polynomial.X^(2*n+2) - p.reverse, ?_, ?_, ?_, ?_, ?_⟩
  · apply (Polynomial.monic_X_pow _).sub_of_left
    rw [Polynomial.degree_X_pow]
    calc p.reverse.degree ≤ ((2*n : ℕ) : WithBot ℕ) := Polynomial.degree_le_of_natDegree_le hr
      _ < _ := by exact_mod_cast (by omega : 2*n < 2*n+2)
  · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · rw [Polynomial.natDegree_X_pow]; omega
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.reverse.natDegree < 2*n+1)]
    simp
  · rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse, hp.1.leadingCoeff]
    simp
  · intro x hx
    letI := invertibleOfNonzero (inv_ne_zero hx)
    have h := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℝ) x⁻¹ p
    rw [invOf_eq_inv, inv_inv, hd] at h
    simp only [Polynomial.eval₂_id] at h
    have e : ∀ a : ℝ, x^(2*n) * (a * (x⁻¹)^(2*n)) = a := by
      intro a
      rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, one_div, ← h, e]

lemma factor (n : ℕ) (Q : Polynomial ℝ) (hQm : Q.Monic) (hQd : Q.natDegree = 2*n+2)
    (hQc : Q.coeff (2*n+1) = 0)
    (hroots : ∀ k : ℕ, 1 ≤ k → k ≤ n → Q.eval (k:ℝ) = 0 ∧ Q.eval (-(k:ℝ)) = 0) :
    ∃ c : ℝ, ∀ x : ℝ, Q.eval x = (x^2 + c) * ∏ k ∈ Finset.Icc 1 n, (x^2 - (k:ℝ)^2) := by
  set f : ℕ → Polynomial ℝ := fun k => Polynomial.X^2 - Polynomial.C ((k:ℝ)^2) with hf
  have hfm : ∀ k, (f k).Monic := fun k => Polynomial.monic_X_pow_sub_C _ two_ne_zero
  have hfd : ∀ k, (f k).natDegree = 2 := by
    intro k
    show (Polynomial.X^2 - Polynomial.C ((k:ℝ)^2)).natDegree = 2
    rw [Polynomial.natDegree_X_pow_sub_C]
  have hfn : ∀ k, (f k).nextCoeff = 0 := by
    intro k
    rw [Polynomial.nextCoeff_of_natDegree_pos (by rw [hfd]; norm_num : 0 < (f k).natDegree), hfd]
    show (Polynomial.X^2 - Polynomial.C ((k:ℝ)^2)).coeff (2 - 1) = 0
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    simp
  have hdvd : (∏ k ∈ Finset.Icc 1 n, f k) ∣ Q := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hij
      show IsCoprime (f i) (f j)
      have hne : (j:ℝ)^2 - (i:ℝ)^2 ≠ 0 := by
        intro h
        have h' : (j:ℝ)^2 = (i:ℝ)^2 := by linarith
        have h'' : j^2 = i^2 := by exact_mod_cast h'
        exact hij (Nat.pow_left_injective two_ne_zero h'').symm
      refine ⟨Polynomial.C ((j:ℝ)^2 - (i:ℝ)^2)⁻¹, -Polynomial.C ((j:ℝ)^2 - (i:ℝ)^2)⁻¹, ?_⟩
      have hC : Polynomial.C ((j:ℝ)^2 - (i:ℝ)^2)⁻¹ *
          (Polynomial.C ((j:ℝ)^2) - Polynomial.C ((i:ℝ)^2)) = 1 := by
        rw [← Polynomial.C_sub, ← Polynomial.C_mul, inv_mul_cancel₀ hne, Polynomial.C_1]
      simp only [hf]
      linear_combination hC
    · intro k hk
      rw [Finset.mem_Icc] at hk
      obtain ⟨h1, h2⟩ := hroots k hk.1 hk.2
      have e : f k = (Polynomial.X - Polynomial.C (k:ℝ)) * (Polynomial.X - Polynomial.C (-(k:ℝ))) := by
        simp only [hf, map_neg, map_pow]
        ring
      rw [e]
      apply IsCoprime.mul_dvd
      · apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        rw [isUnit_iff_ne_zero]
        have : (1:ℝ) ≤ k := by exact_mod_cast hk.1
        intro h
        linarith
      · exact Polynomial.dvd_iff_isRoot.2 h1
      · exact Polynomial.dvd_iff_isRoot.2 h2
  obtain ⟨R, hR⟩ := hdvd
  have hPm : (∏ k ∈ Finset.Icc 1 n, f k).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun k _ => hfm k)
  have hRm : R.Monic := hPm.of_mul_monic_left (by rw [← hR]; exact hQm)
  have hPd : (∏ k ∈ Finset.Icc 1 n, f k).natDegree = 2*n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => hfm k),
      Finset.sum_congr rfl (fun k _ => hfd k), Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    omega
  have hRd : R.natDegree = 2 := by
    have := hPm.natDegree_mul hRm
    rw [← hR, hQd, hPd] at this
    omega
  have hPn : (∏ k ∈ Finset.Icc 1 n, f k).nextCoeff = 0 := by
    rw [Polynomial.Monic.nextCoeff_prod _ _ (fun k _ => hfm k)]
    simp [hfn]
  have eQ : Q.nextCoeff = 0 := by
    rw [Polynomial.nextCoeff_of_natDegree_pos (by omega : 0 < Q.natDegree), hQd,
      show 2*n+2-1 = 2*n+1 by omega, hQc]
  have eR : R.nextCoeff = R.coeff 1 := by
    rw [Polynomial.nextCoeff_of_natDegree_pos (by omega : 0 < R.natDegree), hRd]
  have hR1 : R.coeff 1 = 0 := by
    have := hPm.nextCoeff_mul hRm
    rw [← hR, hPn, zero_add, eQ, eR] at this
    exact this.symm
  have h2 : R.coeff 2 = 1 := by
    rw [← hRd]; exact hRm.coeff_natDegree
  refine ⟨R.coeff 0, fun x => ?_⟩
  have hRe : R.eval x = x^2 + R.coeff 0 := by
    rw [Polynomial.eval_eq_sum_range, hRd]
    simp [Finset.sum_range_succ, hR1, h2]
    try ring
  have hp : ∀ k ∈ Finset.Icc 1 n, (f k).eval x = x^2 - (k:ℝ)^2 := by
    intro k _
    simp [hf]
  rw [hR, Polynomial.eval_mul, Polynomial.eval_prod, Finset.prod_congr rfl hp, hRe]
  ring

lemma prod_at_zero (n : ℕ) (hn : Even n) :
    ∏ k ∈ Finset.Icc 1 n, ((0:ℝ)^2 - (k:ℝ)^2) = ((n ! : ℕ) : ℝ)^2 := by
  have h1 : ∀ k ∈ Finset.Icc 1 n, ((0:ℝ)^2 - (k:ℝ)^2) = (-1) * (k:ℝ)^2 := by
    intro k _
    ring
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
    Nat.card_Icc, Nat.add_sub_cancel, hn.neg_one_pow, one_mul, Finset.prod_pow]
  congr 1
  have h2 : Finset.Icc 1 n = Finset.Ico 1 (n+1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [h2, ← Finset.prod_Ico_id_eq_factorial n, Nat.cast_prod]

lemma mem_S_iff (n : ℕ) (x : ℝ) :
    (∃ k : ℤ, x = k ∧ 1 ≤ |k| ∧ |k| ≤ (n:ℤ)) ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (x = k ∨ x = -k) := by
  constructor
  · rintro ⟨k, rfl, h1, h2⟩
    have habs : |k| = (k.natAbs : ℤ) := Int.abs_eq_natAbs k
    rw [habs] at h1 h2
    refine ⟨k.natAbs, by exact_mod_cast h1, by exact_mod_cast h2, ?_⟩
    rcases Int.natAbs_eq k with h | h
    · left
      have := congrArg (fun z : ℤ => (z : ℝ)) h
      simpa only [Int.cast_natCast] using this
    · right
      have := congrArg (fun z : ℤ => (z : ℝ)) h
      simpa only [Int.cast_neg, Int.cast_natCast] using this
  · rintro ⟨m, h1, h2, h | h⟩
    · refine ⟨(m : ℤ), by simp [h], ?_, ?_⟩
      · rw [Nat.abs_cast]; exact_mod_cast h1
      · rw [Nat.abs_cast]; exact_mod_cast h2
    · refine ⟨-(m : ℤ), by simp [h], ?_, ?_⟩
      · rw [abs_neg, Nat.abs_cast]; exact_mod_cast h1
      · rw [abs_neg, Nat.abs_cast]; exact_mod_cast h2

lemma final_iff (n : ℕ) (hn : n > 0 ∧ Even n) (x : ℝ) :
    ((x ≠ 0 ∧ (x^2 - 1/((n ! : ℕ) : ℝ)^2) * ∏ k ∈ Finset.Icc 1 n, (x^2 - (k:ℝ)^2) = 0) ∧
      ¬ (∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (x = k ∨ x = -k))) ↔
      (x = 1/((n ! : ℕ) : ℝ) ∨ x = -1/((n ! : ℕ) : ℝ)) := by
  obtain ⟨hpos, he⟩ := hn
  have h2 : 2 ≤ n := by
    obtain ⟨m, hm⟩ := he
    omega
  have hf : 2 ≤ n ! := by
    have := Nat.factorial_le h2
    simpa using this
  have hN : (2:ℝ) ≤ ((n ! : ℕ) : ℝ) := by exact_mod_cast hf
  have hpos' : 0 < 1/((n ! : ℕ) : ℝ) := by positivity
  have hlt : 1/((n ! : ℕ) : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hsq : 1/((n ! : ℕ) : ℝ)^2 = (1/((n ! : ℕ) : ℝ))^2 := by
    rw [div_pow, one_pow]
  have hneg : -1/((n ! : ℕ) : ℝ) = -(1/((n ! : ℕ) : ℝ)) := by rw [neg_div]
  rw [hsq, hneg]
  generalize 1/((n ! : ℕ) : ℝ) = a at *
  constructor
  · rintro ⟨⟨hx0, h⟩, hnot⟩
    rcases mul_eq_zero.mp h with h1 | h1
    · have : (x - a) * (x + a) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp this with h3 | h3
      · left; linarith
      · right; linarith
    · obtain ⟨k, hk, hk0⟩ := Finset.prod_eq_zero_iff.mp h1
      rw [Finset.mem_Icc] at hk
      exfalso
      apply hnot
      refine ⟨k, hk.1, hk.2, ?_⟩
      have : (x - k) * (x + k) = 0 := by linear_combination hk0
      rcases mul_eq_zero.mp this with h3 | h3
      · left; linarith
      · right; linarith
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rcases h with h | h
      · rw [h]; exact hpos'.ne'
      · rw [h]; exact (neg_lt_zero.mpr hpos').ne
    · have : x^2 - a^2 = 0 := by
        rcases h with h | h <;> rw [h] <;> ring
      rw [this, zero_mul]
    · rintro ⟨k, hk, _, hx⟩
      have : (1:ℝ) ≤ k := by exact_mod_cast hk
      rcases h with h | h <;> rcases hx with hx | hx <;> linarith

theorem putnam_2023_a2
    (n : ℕ)
    (hn : n > 0 ∧ Even n)
    (p : Polynomial ℝ)
    (hp : Polynomial.Monic p ∧ p.degree = 2*n)
    (S : Set ℝ)
    (hS : S = {x : ℝ | ∃ k : ℤ, x = k ∧ 1 ≤ |k| ∧ |k| ≤ n})
    (hpinv : ∀ k ∈ S, p.eval (1/k) = k^2)
    : {x : ℝ | x ≠ 0 ∧ p.eval (1/x) = x^2} \ S = putnam_2023_a2_solution n := by
  obtain ⟨Q, hQm, hQd, hQc, hQ0, hQev⟩ := rev_poly n p hp
  have hroots : ∀ k : ℕ, 1 ≤ k → k ≤ n → Q.eval (k:ℝ) = 0 ∧ Q.eval (-(k:ℝ)) = 0 := by
    intro k hk1 hkn
    have hkpos : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : (k:ℝ) ∈ S := by
      rw [hS]; exact (mem_S_iff n _).2 ⟨k, hk1, hkn, Or.inl rfl⟩
    have h2 : (-(k:ℝ)) ∈ S := by
      rw [hS]; exact (mem_S_iff n _).2 ⟨k, hk1, hkn, Or.inr rfl⟩
    constructor
    · rw [hQev _ hkpos, hpinv _ h1]; ring
    · rw [hQev _ (neg_ne_zero.mpr hkpos), hpinv _ h2]; ring
  obtain ⟨c, hc⟩ := factor n Q hQm hQd hQc hroots
  have hF : ((n ! : ℕ) : ℝ)^2 ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hc' : c = -1 / ((n ! : ℕ) : ℝ)^2 := by
    have h0 := hc 0
    rw [hQ0, prod_at_zero n hn.2] at h0
    rw [eq_div_iff hF]
    linear_combination -h0
  subst hc'
  have key : ∀ x : ℝ, x ≠ 0 → (p.eval (1/x) = x^2 ↔
      (x^2 - 1/((n ! : ℕ) : ℝ)^2) * ∏ k ∈ Finset.Icc 1 n, (x^2 - (k:ℝ)^2) = 0) := by
    intro x hx
    have hx' : x^(2*n) ≠ 0 := pow_ne_zero _ hx
    have h := hc x
    rw [hQev x hx] at h
    have e : (x^2 - 1/((n ! : ℕ) : ℝ)^2) * ∏ k ∈ Finset.Icc 1 n, (x^2 - (k:ℝ)^2)
        = x^(2*n) * (x^2 - p.eval (1/x)) := by
      linear_combination -h
    rw [e]
    constructor
    · intro h'
      rw [h', sub_self, mul_zero]
    · intro h'
      have h2 : x^(2*n) * (x^2 - p.eval (1/x)) = x^(2*n) * 0 := by
        rw [mul_zero]; exact h'
      have h3 := mul_left_cancel₀ hx' h2
      linarith
  ext x
  have hSx : x ∈ S ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (x = k ∨ x = -k) := by
    rw [hS]; exact mem_S_iff n x
  simp only [Set.mem_diff, Set.mem_setOf_eq, putnam_2023_a2_solution, Set.mem_insert_iff,
    Set.mem_singleton_iff, hSx]
  rw [← final_iff n hn x]
  constructor
  · rintro ⟨⟨hx, h⟩, hns⟩; exact ⟨⟨hx, (key x hx).1 h⟩, hns⟩
  · rintro ⟨⟨hx, h⟩, hns⟩; exact ⟨⟨hx, (key x hx).2 h⟩, hns⟩

#print axioms putnam_2023_a2
