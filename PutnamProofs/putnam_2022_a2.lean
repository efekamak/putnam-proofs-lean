import Mathlib

open Polynomial

-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2022_a2_solution : ℕ → ℕ := fun n => 2*n - 2
/--
Let $n$ be an integer with $n \geq 2$. Over all real polynomials $p(x)$ of degree $n$, what is the largest possible number of negative coefficients of $p(x)^2$?
-/
lemma natDegree_sq_eq (P : ℝ[X]) (n : ℕ) (hP : P.natDegree = n) :
    (P ^ 2).natDegree = 2 * n := by
  rw [Polynomial.natDegree_pow, hP]

lemma sq_coeff_zero_nonneg (P : ℝ[X]) : 0 ≤ (P ^ 2).coeff 0 := by
  rw [pow_two, Polynomial.mul_coeff_zero]
  exact mul_self_nonneg _

lemma sq_coeff_top_nonneg (P : ℝ[X]) (n : ℕ) (hP : P.natDegree = n) :
    0 ≤ (P ^ 2).coeff (2 * n) := by
  rw [← natDegree_sq_eq P n hP, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_pow]
  exact sq_nonneg _
lemma exists_nonneg_mid_coeff (P : ℝ[X]) (n : ℕ) (hn : n ≥ 2) (hP : P.natDegree = n) :
    ∃ i, 1 ≤ i ∧ i ≤ 2 * n - 1 ∧ 0 ≤ (P ^ 2).coeff i := by
  by_contra hc
  push_neg at hc
  have h1 := hc 1 le_rfl (by omega)
  have hcoeff : ∀ (R : ℝ[X]) (k : ℕ), (R^2).coeff k
      = ∑ i ∈ Finset.range (k+1), R.coeff i * R.coeff (k - i) := by
    intro R k
    rw [sq, coeff_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => R.coeff i * R.coeff j) k
  have h0 : P.coeff 0 ≠ 0 := by
    intro h0
    rw [hcoeff] at h1
    simp [Finset.sum_range_succ, h0] at h1
  obtain ⟨Q, hQ2, hQn, hQ0⟩ : ∃ Q : ℝ[X], Q^2 = P^2 ∧ Q.natDegree = n ∧ 0 < Q.coeff 0 := by
    rcases lt_or_gt_of_ne h0 with h | h
    · exact ⟨-P, by ring, by rw [natDegree_neg, hP], by simpa using h⟩
    · exact ⟨P, rfl, hP, h⟩
  rw [← hQ2] at hc
  have neg : ∀ k, 1 ≤ k → k ≤ n → Q.coeff k < 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk1 hkn
      obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
      have h2 := hc (m+1) hk1 (by omega)
      rw [hcoeff, Finset.sum_range_succ, Finset.sum_range_succ'] at h2
      have hs : 0 ≤ ∑ i ∈ Finset.range m, Q.coeff (i+1) * Q.coeff (m+1-(i+1)) := by
        apply Finset.sum_nonneg
        intro i hi
        rw [Finset.mem_range] at hi
        have a := ih (i+1) (by omega) (by omega) (by omega)
        have b := ih (m+1-(i+1)) (by omega) (by omega) (by omega)
        exact (mul_pos_of_neg_of_neg a b).le
      simp only [Nat.sub_zero, Nat.sub_self] at h2
      by_contra hh
      push_neg at hh
      nlinarith [mul_nonneg hQ0.le hh]
  have h3 := hc (2*n-1) (by omega) le_rfl
  rw [hcoeff] at h3
  apply absurd h3 (not_lt.mpr _)
  apply Finset.sum_nonneg
  intro i hi
  rw [Finset.mem_range] at hi
  by_cases hi' : n < i
  · rw [coeff_eq_zero_of_natDegree_lt (p := Q) (n := i) (by omega), zero_mul]
  by_cases hj : n < 2 * n - 1 - i
  · rw [coeff_eq_zero_of_natDegree_lt (p := Q) (n := 2 * n - 1 - i) (by omega), mul_zero]
  have a := neg i (by omega) (by omega)
  have b := neg (2 * n - 1 - i) (by omega) (by omega)
  exact (mul_pos_of_neg_of_neg a b).le
lemma count_le (n : ℕ) (f : ℕ → ℝ) (h0 : 0 ≤ f 0) (h2n : 0 ≤ f (2 * n))
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * n - 1) (hi : 0 ≤ f i) :
    (∑ j ∈ Finset.range (2 * n + 1), (if f j < 0 then (1 : ℕ) else 0)) ≤ 2 * n - 2 := by
  rw [← Finset.card_filter]
  have hsub : (Finset.range (2 * n + 1)).filter (fun j => f j < 0) ⊆
      (((Finset.range (2 * n + 1)).erase 0).erase (2 * n)).erase i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨hj1, hj2⟩ := hj
    simp only [Finset.mem_erase]
    refine ⟨?_, ?_, ?_, hj1⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
    · rintro rfl; linarith
  refine (Finset.card_le_card hsub).trans ?_
  have m0 : (0 : ℕ) ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
  have m1 : 2 * n ∈ (Finset.range (2 * n + 1)).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  have m2 : i ∈ ((Finset.range (2 * n + 1)).erase 0).erase (2 * n) :=
    Finset.mem_erase.mpr ⟨by omega,
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩
  rw [Finset.card_erase_of_mem m2, Finset.card_erase_of_mem m1,
    Finset.card_erase_of_mem m0, Finset.card_range]
  omega
lemma exists_poly_count (n : ℕ) (hn : n ≥ 2) :
    ∃ P : ℝ[X], P.natDegree = n ∧
      (∑ i ∈ Finset.range (2 * n + 1), (if (P ^ 2).coeff i < 0 then (1 : ℕ) else 0)) = 2 * n - 2 := by
  set c : ℝ := 1/(2*n+1) with hc
  have hc0 : 0 < c := by positivity
  have hcn : (2*n+1 : ℝ) * c = 1 := by rw [hc]; field_simp
  have hcsq : (2*n+1 : ℝ) * c^2 = c := by rw [sq, ← mul_assoc, hcn, one_mul]
  let a : ℕ → ℝ := fun i => if i = 0 ∨ i = n then 1 else if i < n then -c else 0
  let P : ℝ[X] := ∑ i ∈ Finset.range (n+1), C (a i) * X^i
  have ha1 : ∀ i, i = 0 ∨ i = n → a i = 1 := fun i h => if_pos h
  have ha2 : ∀ i, 0 < i → i < n → a i = -c := by
    intro i h1 h2; simp only [a]; rw [if_neg (by omega), if_pos h2]
  have ha3 : ∀ i, n < i → a i = 0 := by
    intro i h; simp only [a]; rw [if_neg (by omega), if_neg (by omega)]
  have hP : ∀ k, P.coeff k = a k := by
    intro k
    have hsum : P.coeff k = ∑ i ∈ Finset.range (n+1), (C (a i) * X^i).coeff k := by
      show (lcoeff ℝ k) P = _
      simp only [P, map_sum, lcoeff_apply]
    rw [hsum]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [ha3 k (by omega)]
  have hdeg : P.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN; rw [hP, ha3 N hN]
    · rw [hP, ha1 n (Or.inr rfl)]; norm_num
  have key : ∀ k, 1 ≤ k → k ≤ 2*n-1 → k ≠ n → (P^2).coeff k < 0 := by
    intro k h1 h2 h3
    rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * P.coeff j)]
    simp only [hP]
    obtain ⟨s, t, hst, hs, ht, es, et, ho⟩ : ∃ s t, s ≠ t ∧ s ∈ Finset.range (k+1) ∧
        t ∈ Finset.range (k+1) ∧ a s * a (k - s) = -c ∧ a t * a (k-t) = -c ∧
        ∀ x ≤ k, x ≠ s → x ≠ t → a x * a (k-x) ≤ c^2 := by
      have hz : ∀ x ≤ k, 0 < x → x ≠ n → 0 < k - x → k - x ≠ n → a x * a (k-x) ≤ c^2 := by
        intro x hx p1 p2 p3 p4
        rcases lt_or_gt_of_ne p2 with q | q
        · rcases lt_or_gt_of_ne p4 with r | r
          · rw [ha2 x p1 q, ha2 _ p3 r]; nlinarith
          · rw [ha3 _ r, mul_zero]; positivity
        · rw [ha3 _ q, zero_mul]; positivity
      rcases lt_or_gt_of_ne h3 with h | h
      · refine ⟨0, k, by omega, by simp, by simp, ?_, ?_, ?_⟩
        · rw [ha1 0 (Or.inl rfl), Nat.sub_zero, ha2 k (by omega) h, one_mul]
        · rw [Nat.sub_self, ha1 0 (Or.inl rfl), ha2 k (by omega) h, mul_one]
        · intro x hx hx1 hx2
          exact hz x hx (by omega) (by omega) (by omega) (by omega)
      · refine ⟨k - n, n, by omega, Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega), ?_, ?_, ?_⟩
        · rw [show k - (k - n) = n by omega, ha1 n (Or.inr rfl), ha2 (k-n) (by omega) (by omega), mul_one]
        · rw [ha1 n (Or.inr rfl), ha2 (k-n) (by omega) (by omega), one_mul]
        · intro x hx hx1 hx2
          by_cases hxn : n < x
          · rw [ha3 x hxn, zero_mul]; positivity
          · by_cases hkx : n < k - x
            · rw [ha3 _ hkx, mul_zero]; positivity
            · exact hz x hx (by omega) (by omega) (by omega) (by omega)
    have hts : t ∈ (Finset.range (k+1)).erase s := Finset.mem_erase.2 ⟨hst.symm, ht⟩
    rw [← Finset.add_sum_erase _ _ hs, ← Finset.add_sum_erase _ _ hts, es, et]
    have hb : ∑ x ∈ ((Finset.range (k+1)).erase s).erase t, a x * a (k-x)
        ≤ (((Finset.range (k+1)).erase s).erase t).card • c^2 := by
      apply Finset.sum_le_card_nsmul
      intro x hx
      simp only [Finset.mem_erase, Finset.mem_range] at hx
      exact ho x (by omega) hx.2.1 hx.1
    have hcard : (((Finset.range (k+1)).erase s).erase t).card ≤ 2*n := by
      rw [Finset.card_erase_of_mem hts, Finset.card_erase_of_mem hs, Finset.card_range]; omega
    rw [nsmul_eq_mul] at hb
    have h5 : ((((Finset.range (k+1)).erase s).erase t).card : ℝ) ≤ 2*n := by
      exact_mod_cast hcard
    have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg c)
    have h7 : 0 ≤ c^2 := sq_nonneg c
    linarith
  refine ⟨P, hdeg, le_antisymm ?_ ?_⟩
  · obtain ⟨i, h1, h2, h3⟩ := exists_nonneg_mid_coeff P n hn hdeg
    exact count_le n (fun j => (P^2).coeff j) (sq_coeff_zero_nonneg P)
      (sq_coeff_top_nonneg P n hdeg) i h1 h2 h3
  · rw [← Finset.card_filter]
    have hsub : Finset.range (2*n+1) \ {0, n, 2*n} ⊆
        (Finset.range (2*n+1)).filter (fun i => (P^2).coeff i < 0) := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hx.1, key x (by omega) (by omega) hx.2.2.1⟩
    refine le_trans ?_ (Finset.card_le_card hsub)
    have h3 : ({0, n, 2*n} : Finset ℕ).card ≤ 3 := Finset.card_le_three
    have := Finset.le_card_sdiff {0, n, 2*n} (Finset.range (2*n+1))
    rw [Finset.card_range] at this
    omega

theorem putnam_2022_a2
    (n : ℕ)
    (hn : n ≥ 2)
    (S : Set ℝ[X])
    (hS : S = {P | natDegree P = n})
    (negs : ℝ[X] → ℕ)
    (hnegs : ∀ P : ℝ[X], negs P = ∑ i ∈ Finset.range (P.natDegree + 1), if P.coeff i < 0 then 1 else 0)
    : sSup {negs (P^2) | P ∈ S} = putnam_2022_a2_solution n := by
  subst hS
  have hd : ∀ P : ℝ[X], P.natDegree = n →
      negs (P ^ 2) = ∑ i ∈ Finset.range (2 * n + 1),
        (if (P ^ 2).coeff i < 0 then (1 : ℕ) else 0) := by
    intro P hP
    rw [hnegs, natDegree_sq_eq P n hP]
  show sSup _ = 2 * n - 2
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨P, hP, hc⟩ := exists_poly_count n hn
    exact ⟨P, hP, by rw [hd P hP, hc]⟩
  · rintro m ⟨P, hP, rfl⟩
    rw [hd P hP]
    obtain ⟨i, hi1, hi2, hi⟩ := exists_nonneg_mid_coeff P n hn hP
    exact count_le n (fun j => (P ^ 2).coeff j) (sq_coeff_zero_nonneg P)
      (sq_coeff_top_nonneg P n hP) i hi1 hi2 hi

#print axioms putnam_2022_a2
