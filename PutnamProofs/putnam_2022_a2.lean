import Mathlib

open Polynomial

-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2022_a2_solution : â„• â†’ â„• := fun n => 2*n - 2
/--
Let $n$ be an integer with $n \geq 2$. Over all real polynomials $p(x)$ of degree $n$, what is the largest possible number of negative coefficients of $p(x)^2$?
-/
lemma natDegree_sq_eq (P : â„[X]) (n : â„•) (hP : P.natDegree = n) :
    (P ^ 2).natDegree = 2 * n := by
  rw [Polynomial.natDegree_pow, hP]

lemma sq_coeff_zero_nonneg (P : â„[X]) : 0 â‰¤ (P ^ 2).coeff 0 := by
  rw [pow_two, Polynomial.mul_coeff_zero]
  exact mul_self_nonneg _

lemma sq_coeff_top_nonneg (P : â„[X]) (n : â„•) (hP : P.natDegree = n) :
    0 â‰¤ (P ^ 2).coeff (2 * n) := by
  rw [â† natDegree_sq_eq P n hP, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_pow]
  exact sq_nonneg _
lemma exists_nonneg_mid_coeff (P : â„[X]) (n : â„•) (hn : n â‰¥ 2) (hP : P.natDegree = n) :
    âˆƒ i, 1 â‰¤ i âˆ§ i â‰¤ 2 * n - 1 âˆ§ 0 â‰¤ (P ^ 2).coeff i := by
  by_contra hc
  push_neg at hc
  have h1 := hc 1 le_rfl (by omega)
  have hcoeff : âˆ€ (R : â„[X]) (k : â„•), (R^2).coeff k
      = âˆ‘ i âˆˆ Finset.range (k+1), R.coeff i * R.coeff (k - i) := by
    intro R k
    rw [sq, coeff_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => R.coeff i * R.coeff j) k
  have h0 : P.coeff 0 â‰  0 := by
    intro h0
    rw [hcoeff] at h1
    simp [Finset.sum_range_succ, h0] at h1
  obtain âŸ¨Q, hQ2, hQn, hQ0âŸ© : âˆƒ Q : â„[X], Q^2 = P^2 âˆ§ Q.natDegree = n âˆ§ 0 < Q.coeff 0 := by
    rcases lt_or_gt_of_ne h0 with h | h
    Â· exact âŸ¨-P, by ring, by rw [natDegree_neg, hP], by simpa using hâŸ©
    Â· exact âŸ¨P, rfl, hP, hâŸ©
  rw [â† hQ2] at hc
  have neg : âˆ€ k, 1 â‰¤ k â†’ k â‰¤ n â†’ Q.coeff k < 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk1 hkn
      obtain âŸ¨m, rflâŸ© : âˆƒ m, k = m+1 := âŸ¨k-1, by omegaâŸ©
      have h2 := hc (m+1) hk1 (by omega)
      rw [hcoeff, Finset.sum_range_succ, Finset.sum_range_succ'] at h2
      have hs : 0 â‰¤ âˆ‘ i âˆˆ Finset.range m, Q.coeff (i+1) * Q.coeff (m+1-(i+1)) := by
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
  Â· rw [coeff_eq_zero_of_natDegree_lt (p := Q) (n := i) (by omega), zero_mul]
  by_cases hj : n < 2 * n - 1 - i
  Â· rw [coeff_eq_zero_of_natDegree_lt (p := Q) (n := 2 * n - 1 - i) (by omega), mul_zero]
  have a := neg i (by omega) (by omega)
  have b := neg (2 * n - 1 - i) (by omega) (by omega)
  exact (mul_pos_of_neg_of_neg a b).le
lemma count_le (n : â„•) (f : â„• â†’ â„) (h0 : 0 â‰¤ f 0) (h2n : 0 â‰¤ f (2 * n))
    (i : â„•) (hi1 : 1 â‰¤ i) (hi2 : i â‰¤ 2 * n - 1) (hi : 0 â‰¤ f i) :
    (âˆ‘ j âˆˆ Finset.range (2 * n + 1), (if f j < 0 then (1 : â„•) else 0)) â‰¤ 2 * n - 2 := by
  rw [â† Finset.card_filter]
  have hsub : (Finset.range (2 * n + 1)).filter (fun j => f j < 0) âŠ†
      (((Finset.range (2 * n + 1)).erase 0).erase (2 * n)).erase i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain âŸ¨hj1, hj2âŸ© := hj
    simp only [Finset.mem_erase]
    refine âŸ¨?_, ?_, ?_, hj1âŸ©
    Â· rintro rfl; linarith
    Â· rintro rfl; linarith
    Â· rintro rfl; linarith
  refine (Finset.card_le_card hsub).trans ?_
  have m0 : (0 : â„•) âˆˆ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
  have m1 : 2 * n âˆˆ (Finset.range (2 * n + 1)).erase 0 :=
    Finset.mem_erase.mpr âŸ¨by omega, Finset.mem_range.mpr (by omega)âŸ©
  have m2 : i âˆˆ ((Finset.range (2 * n + 1)).erase 0).erase (2 * n) :=
    Finset.mem_erase.mpr âŸ¨by omega,
      Finset.mem_erase.mpr âŸ¨by omega, Finset.mem_range.mpr (by omega)âŸ©âŸ©
  rw [Finset.card_erase_of_mem m2, Finset.card_erase_of_mem m1,
    Finset.card_erase_of_mem m0, Finset.card_range]
  omega
lemma exists_poly_count (n : â„•) (hn : n â‰¥ 2) :
    âˆƒ P : â„[X], P.natDegree = n âˆ§
      (âˆ‘ i âˆˆ Finset.range (2 * n + 1), (if (P ^ 2).coeff i < 0 then (1 : â„•) else 0)) = 2 * n - 2 := by
  set c : â„ := 1/(2*n+1) with hc
  have hc0 : 0 < c := by positivity
  have hcn : (2*n+1 : â„) * c = 1 := by rw [hc]; field_simp
  have hcsq : (2*n+1 : â„) * c^2 = c := by rw [sq, â† mul_assoc, hcn, one_mul]
  let a : â„• â†’ â„ := fun i => if i = 0 âˆ¨ i = n then 1 else if i < n then -c else 0
  let P : â„[X] := âˆ‘ i âˆˆ Finset.range (n+1), C (a i) * X^i
  have ha1 : âˆ€ i, i = 0 âˆ¨ i = n â†’ a i = 1 := fun i h => if_pos h
  have ha2 : âˆ€ i, 0 < i â†’ i < n â†’ a i = -c := by
    intro i h1 h2; simp only [a]; rw [if_neg (by omega), if_pos h2]
  have ha3 : âˆ€ i, n < i â†’ a i = 0 := by
    intro i h; simp only [a]; rw [if_neg (by omega), if_neg (by omega)]
  have hP : âˆ€ k, P.coeff k = a k := by
    intro k
    have hsum : P.coeff k = âˆ‘ i âˆˆ Finset.range (n+1), (C (a i) * X^i).coeff k := by
      show (lcoeff â„ k) P = _
      simp only [P, map_sum, lcoeff_apply]
    rw [hsum]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    Â· rfl
    Â· rw [ha3 k (by omega)]
  have hdeg : P.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    Â· rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN; rw [hP, ha3 N hN]
    Â· rw [hP, ha1 n (Or.inr rfl)]; norm_num
  have key : âˆ€ k, 1 â‰¤ k â†’ k â‰¤ 2*n-1 â†’ k â‰  n â†’ (P^2).coeff k < 0 := by
    intro k h1 h2 h3
    rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * P.coeff j)]
    simp only [hP]
    obtain âŸ¨s, t, hst, hs, ht, es, et, hoâŸ© : âˆƒ s t, s â‰  t âˆ§ s âˆˆ Finset.range (k+1) âˆ§
        t âˆˆ Finset.range (k+1) âˆ§ a s * a (k - s) = -c âˆ§ a t * a (k-t) = -c âˆ§
        âˆ€ x â‰¤ k, x â‰  s â†’ x â‰  t â†’ a x * a (k-x) â‰¤ c^2 := by
      have hz : âˆ€ x â‰¤ k, 0 < x â†’ x â‰  n â†’ 0 < k - x â†’ k - x â‰  n â†’ a x * a (k-x) â‰¤ c^2 := by
        intro x hx p1 p2 p3 p4
        rcases lt_or_gt_of_ne p2 with q | q
        Â· rcases lt_or_gt_of_ne p4 with r | r
          Â· rw [ha2 x p1 q, ha2 _ p3 r]; nlinarith
          Â· rw [ha3 _ r, mul_zero]; positivity
        Â· rw [ha3 _ q, zero_mul]; positivity
      rcases lt_or_gt_of_ne h3 with h | h
      Â· refine âŸ¨0, k, by omega, by simp, by simp, ?_, ?_, ?_âŸ©
        Â· rw [ha1 0 (Or.inl rfl), Nat.sub_zero, ha2 k (by omega) h, one_mul]
        Â· rw [Nat.sub_self, ha1 0 (Or.inl rfl), ha2 k (by omega) h, mul_one]
        Â· intro x hx hx1 hx2
          exact hz x hx (by omega) (by omega) (by omega) (by omega)
      Â· refine âŸ¨k - n, n, by omega, Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega), ?_, ?_, ?_âŸ©
        Â· rw [show k - (k - n) = n by omega, ha1 n (Or.inr rfl), ha2 (k-n) (by omega) (by omega), mul_one]
        Â· rw [ha1 n (Or.inr rfl), ha2 (k-n) (by omega) (by omega), one_mul]
        Â· intro x hx hx1 hx2
          by_cases hxn : n < x
          Â· rw [ha3 x hxn, zero_mul]; positivity
          Â· by_cases hkx : n < k - x
            Â· rw [ha3 _ hkx, mul_zero]; positivity
            Â· exact hz x hx (by omega) (by omega) (by omega) (by omega)
    have hts : t âˆˆ (Finset.range (k+1)).erase s := Finset.mem_erase.2 âŸ¨hst.symm, htâŸ©
    rw [â† Finset.add_sum_erase _ _ hs, â† Finset.add_sum_erase _ _ hts, es, et]
    have hb : âˆ‘ x âˆˆ ((Finset.range (k+1)).erase s).erase t, a x * a (k-x)
        â‰¤ (((Finset.range (k+1)).erase s).erase t).card â€¢ c^2 := by
      apply Finset.sum_le_card_nsmul
      intro x hx
      simp only [Finset.mem_erase, Finset.mem_range] at hx
      exact ho x (by omega) hx.2.1 hx.1
    have hcard : (((Finset.range (k+1)).erase s).erase t).card â‰¤ 2*n := by
      rw [Finset.card_erase_of_mem hts, Finset.card_erase_of_mem hs, Finset.card_range]; omega
    rw [nsmul_eq_mul] at hb
    have h5 : ((((Finset.range (k+1)).erase s).erase t).card : â„) â‰¤ 2*n := by
      exact_mod_cast hcard
    have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg c)
    have h7 : 0 â‰¤ c^2 := sq_nonneg c
    linarith
  refine âŸ¨P, hdeg, le_antisymm ?_ ?_âŸ©
  Â· obtain âŸ¨i, h1, h2, h3âŸ© := exists_nonneg_mid_coeff P n hn hdeg
    exact count_le n (fun j => (P^2).coeff j) (sq_coeff_zero_nonneg P)
      (sq_coeff_top_nonneg P n hdeg) i h1 h2 h3
  Â· rw [â† Finset.card_filter]
    have hsub : Finset.range (2*n+1) \ {0, n, 2*n} âŠ†
        (Finset.range (2*n+1)).filter (fun i => (P^2).coeff i < 0) := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact Finset.mem_filter.2 âŸ¨Finset.mem_range.2 hx.1, key x (by omega) (by omega) hx.2.2.1âŸ©
    refine le_trans ?_ (Finset.card_le_card hsub)
    have h3 : ({0, n, 2*n} : Finset â„•).card â‰¤ 3 := Finset.card_le_three
    have := Finset.le_card_sdiff {0, n, 2*n} (Finset.range (2*n+1))
    rw [Finset.card_range] at this
    omega

theorem putnam_2022_a2
    (n : â„•)
    (hn : n â‰¥ 2)
    (S : Set â„[X])
    (hS : S = {P | natDegree P = n})
    (negs : â„[X] â†’ â„•)
    (hnegs : âˆ€ P : â„[X], negs P = âˆ‘ i âˆˆ Finset.range (P.natDegree + 1), if P.coeff i < 0 then 1 else 0)
    : sSup {negs (P^2) | P âˆˆ S} = putnam_2022_a2_solution n := by
  subst hS
  have hd : âˆ€ P : â„[X], P.natDegree = n â†’
      negs (P ^ 2) = âˆ‘ i âˆˆ Finset.range (2 * n + 1),
        (if (P ^ 2).coeff i < 0 then (1 : â„•) else 0) := by
    intro P hP
    rw [hnegs, natDegree_sq_eq P n hP]
  show sSup _ = 2 * n - 2
  apply IsGreatest.csSup_eq
  constructor
  Â· obtain âŸ¨P, hP, hcâŸ© := exists_poly_count n hn
    exact âŸ¨P, hP, by rw [hd P hP, hc]âŸ©
  Â· rintro m âŸ¨P, hP, rflâŸ©
    rw [hd P hP]
    obtain âŸ¨i, hi1, hi2, hiâŸ© := exists_nonneg_mid_coeff P n hn hP
    exact count_le n (fun j => (P ^ 2).coeff j) (sq_coeff_zero_nonneg P)
      (sq_coeff_top_nonneg P n hP) i hi1 hi2 hi

#print axioms putnam_2022_a2
