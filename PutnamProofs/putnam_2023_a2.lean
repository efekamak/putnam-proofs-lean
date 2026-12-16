import Mathlib

open Nat

-- The answer below is PutnamBench's reference answer, given to the prover.
noncomputable abbrev putnam_2023_a2_solution : â„• â†’ Set â„ := fun n => {(1 : â„)/(factorial n), -(1 : â„)/(factorial n)}
/--
Let $n$ be an even positive integer. Let $p$ be a monic, real polynomial of degree $2n$; that is to say, $p(x) = x^{2n} + a_{2n-1} x^{2n-1} + \cdots + a_1 x + a_0$ for some real coefficients $a_0, \dots, a_{2n-1}$. Suppose that $p(1/k) = k^2$ for all integers $k$ such that $1 \leq |k| \leq n$. Find all other real numbers $x$ for which $p(1/x) = x^2$.
-/
lemma rev_poly (n : â„•) (p : Polynomial â„) (hp : Polynomial.Monic p âˆ§ p.degree = 2*n) :
    âˆƒ Q : Polynomial â„, Q.Monic âˆ§ Q.natDegree = 2*n+2 âˆ§ Q.coeff (2*n+1) = 0 âˆ§
      Q.eval 0 = -1 âˆ§ âˆ€ x : â„, x â‰  0 â†’ Q.eval x = x^(2*n+2) - x^(2*n) * p.eval (1/x) := by
  have hd : p.natDegree = 2*n :=
    Polynomial.natDegree_eq_of_degree_eq_some (by rw [hp.2]; norm_cast)
  have hr : p.reverse.natDegree â‰¤ 2*n := hd â–¸ p.reverse_natDegree_le
  refine âŸ¨Polynomial.X^(2*n+2) - p.reverse, ?_, ?_, ?_, ?_, ?_âŸ©
  Â· apply (Polynomial.monic_X_pow _).sub_of_left
    rw [Polynomial.degree_X_pow]
    calc p.reverse.degree â‰¤ ((2*n : â„•) : WithBot â„•) := Polynomial.degree_le_of_natDegree_le hr
      _ < _ := by exact_mod_cast (by omega : 2*n < 2*n+2)
  Â· rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    Â· simp
    Â· rw [Polynomial.natDegree_X_pow]; omega
  Â· rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.reverse.natDegree < 2*n+1)]
    simp
  Â· rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      â† Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse, hp.1.leadingCoeff]
    simp
  Â· intro x hx
    letI := invertibleOfNonzero (inv_ne_zero hx)
    have h := Polynomial.evalâ‚‚_reverse_mul_pow (RingHom.id â„) xâ»Â¹ p
    rw [invOf_eq_inv, inv_inv, hd] at h
    simp only [Polynomial.evalâ‚‚_id] at h
    have e : âˆ€ a : â„, x^(2*n) * (a * (xâ»Â¹)^(2*n)) = a := by
      intro a
      rw [mul_left_comm, â† mul_pow, mul_inv_cancelâ‚€ hx, one_pow, mul_one]
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, one_div, â† h, e]

lemma factor (n : â„•) (Q : Polynomial â„) (hQm : Q.Monic) (hQd : Q.natDegree = 2*n+2)
    (hQc : Q.coeff (2*n+1) = 0)
    (hroots : âˆ€ k : â„•, 1 â‰¤ k â†’ k â‰¤ n â†’ Q.eval (k:â„) = 0 âˆ§ Q.eval (-(k:â„)) = 0) :
    âˆƒ c : â„, âˆ€ x : â„, Q.eval x = (x^2 + c) * âˆ k âˆˆ Finset.Icc 1 n, (x^2 - (k:â„)^2) := by
  set f : â„• â†’ Polynomial â„ := fun k => Polynomial.X^2 - Polynomial.C ((k:â„)^2) with hf
  have hfm : âˆ€ k, (f k).Monic := fun k => Polynomial.monic_X_pow_sub_C _ two_ne_zero
  have hfd : âˆ€ k, (f k).natDegree = 2 := by
    intro k
    show (Polynomial.X^2 - Polynomial.C ((k:â„)^2)).natDegree = 2
    rw [Polynomial.natDegree_X_pow_sub_C]
  have hfn : âˆ€ k, (f k).nextCoeff = 0 := by
    intro k
    rw [Polynomial.nextCoeff_of_natDegree_pos (by rw [hfd]; norm_num : 0 < (f k).natDegree), hfd]
    show (Polynomial.X^2 - Polynomial.C ((k:â„)^2)).coeff (2 - 1) = 0
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    simp
  have hdvd : (âˆ k âˆˆ Finset.Icc 1 n, f k) âˆ£ Q := by
    apply Finset.prod_dvd_of_coprime
    Â· intro i hi j hj hij
      show IsCoprime (f i) (f j)
      have hne : (j:â„)^2 - (i:â„)^2 â‰  0 := by
        intro h
        have h' : (j:â„)^2 = (i:â„)^2 := by linarith
        have h'' : j^2 = i^2 := by exact_mod_cast h'
        exact hij (Nat.pow_left_injective two_ne_zero h'').symm
      refine âŸ¨Polynomial.C ((j:â„)^2 - (i:â„)^2)â»Â¹, -Polynomial.C ((j:â„)^2 - (i:â„)^2)â»Â¹, ?_âŸ©
      have hC : Polynomial.C ((j:â„)^2 - (i:â„)^2)â»Â¹ *
          (Polynomial.C ((j:â„)^2) - Polynomial.C ((i:â„)^2)) = 1 := by
        rw [â† Polynomial.C_sub, â† Polynomial.C_mul, inv_mul_cancelâ‚€ hne, Polynomial.C_1]
      simp only [hf]
      linear_combination hC
    Â· intro k hk
      rw [Finset.mem_Icc] at hk
      obtain âŸ¨h1, h2âŸ© := hroots k hk.1 hk.2
      have e : f k = (Polynomial.X - Polynomial.C (k:â„)) * (Polynomial.X - Polynomial.C (-(k:â„))) := by
        simp only [hf, map_neg, map_pow]
        ring
      rw [e]
      apply IsCoprime.mul_dvd
      Â· apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        rw [isUnit_iff_ne_zero]
        have : (1:â„) â‰¤ k := by exact_mod_cast hk.1
        intro h
        linarith
      Â· exact Polynomial.dvd_iff_isRoot.2 h1
      Â· exact Polynomial.dvd_iff_isRoot.2 h2
  obtain âŸ¨R, hRâŸ© := hdvd
  have hPm : (âˆ k âˆˆ Finset.Icc 1 n, f k).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun k _ => hfm k)
  have hRm : R.Monic := hPm.of_mul_monic_left (by rw [â† hR]; exact hQm)
  have hPd : (âˆ k âˆˆ Finset.Icc 1 n, f k).natDegree = 2*n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => hfm k),
      Finset.sum_congr rfl (fun k _ => hfd k), Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    omega
  have hRd : R.natDegree = 2 := by
    have := hPm.natDegree_mul hRm
    rw [â† hR, hQd, hPd] at this
    omega
  have hPn : (âˆ k âˆˆ Finset.Icc 1 n, f k).nextCoeff = 0 := by
    rw [Polynomial.Monic.nextCoeff_prod _ _ (fun k _ => hfm k)]
    simp [hfn]
  have eQ : Q.nextCoeff = 0 := by
    rw [Polynomial.nextCoeff_of_natDegree_pos (by omega : 0 < Q.natDegree), hQd,
      show 2*n+2-1 = 2*n+1 by omega, hQc]
  have eR : R.nextCoeff = R.coeff 1 := by
    rw [Polynomial.nextCoeff_of_natDegree_pos (by omega : 0 < R.natDegree), hRd]
  have hR1 : R.coeff 1 = 0 := by
    have := hPm.nextCoeff_mul hRm
    rw [â† hR, hPn, zero_add, eQ, eR] at this
    exact this.symm
  have h2 : R.coeff 2 = 1 := by
    rw [â† hRd]; exact hRm.coeff_natDegree
  refine âŸ¨R.coeff 0, fun x => ?_âŸ©
  have hRe : R.eval x = x^2 + R.coeff 0 := by
    rw [Polynomial.eval_eq_sum_range, hRd]
    simp [Finset.sum_range_succ, hR1, h2]
    try ring
  have hp : âˆ€ k âˆˆ Finset.Icc 1 n, (f k).eval x = x^2 - (k:â„)^2 := by
    intro k _
    simp [hf]
  rw [hR, Polynomial.eval_mul, Polynomial.eval_prod, Finset.prod_congr rfl hp, hRe]
  ring

lemma prod_at_zero (n : â„•) (hn : Even n) :
    âˆ k âˆˆ Finset.Icc 1 n, ((0:â„)^2 - (k:â„)^2) = ((n ! : â„•) : â„)^2 := by
  have h1 : âˆ€ k âˆˆ Finset.Icc 1 n, ((0:â„)^2 - (k:â„)^2) = (-1) * (k:â„)^2 := by
    intro k _
    ring
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
    Nat.card_Icc, Nat.add_sub_cancel, hn.neg_one_pow, one_mul, Finset.prod_pow]
  congr 1
  have h2 : Finset.Icc 1 n = Finset.Ico 1 (n+1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [h2, â† Finset.prod_Ico_id_eq_factorial n, Nat.cast_prod]

lemma mem_S_iff (n : â„•) (x : â„) :
    (âˆƒ k : â„¤, x = k âˆ§ 1 â‰¤ |k| âˆ§ |k| â‰¤ (n:â„¤)) â†” âˆƒ k : â„•, 1 â‰¤ k âˆ§ k â‰¤ n âˆ§ (x = k âˆ¨ x = -k) := by
  constructor
  Â· rintro âŸ¨k, rfl, h1, h2âŸ©
    have habs : |k| = (k.natAbs : â„¤) := Int.abs_eq_natAbs k
    rw [habs] at h1 h2
    refine âŸ¨k.natAbs, by exact_mod_cast h1, by exact_mod_cast h2, ?_âŸ©
    rcases Int.natAbs_eq k with h | h
    Â· left
      have := congrArg (fun z : â„¤ => (z : â„)) h
      simpa only [Int.cast_natCast] using this
    Â· right
      have := congrArg (fun z : â„¤ => (z : â„)) h
      simpa only [Int.cast_neg, Int.cast_natCast] using this
  Â· rintro âŸ¨m, h1, h2, h | hâŸ©
    Â· refine âŸ¨(m : â„¤), by simp [h], ?_, ?_âŸ©
      Â· rw [Nat.abs_cast]; exact_mod_cast h1
      Â· rw [Nat.abs_cast]; exact_mod_cast h2
    Â· refine âŸ¨-(m : â„¤), by simp [h], ?_, ?_âŸ©
      Â· rw [abs_neg, Nat.abs_cast]; exact_mod_cast h1
      Â· rw [abs_neg, Nat.abs_cast]; exact_mod_cast h2

lemma final_iff (n : â„•) (hn : n > 0 âˆ§ Even n) (x : â„) :
    ((x â‰  0 âˆ§ (x^2 - 1/((n ! : â„•) : â„)^2) * âˆ k âˆˆ Finset.Icc 1 n, (x^2 - (k:â„)^2) = 0) âˆ§
      Â¬ (âˆƒ k : â„•, 1 â‰¤ k âˆ§ k â‰¤ n âˆ§ (x = k âˆ¨ x = -k))) â†”
      (x = 1/((n ! : â„•) : â„) âˆ¨ x = -1/((n ! : â„•) : â„)) := by
  obtain âŸ¨hpos, heâŸ© := hn
  have h2 : 2 â‰¤ n := by
    obtain âŸ¨m, hmâŸ© := he
    omega
  have hf : 2 â‰¤ n ! := by
    have := Nat.factorial_le h2
    simpa using this
  have hN : (2:â„) â‰¤ ((n ! : â„•) : â„) := by exact_mod_cast hf
  have hpos' : 0 < 1/((n ! : â„•) : â„) := by positivity
  have hlt : 1/((n ! : â„•) : â„) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hsq : 1/((n ! : â„•) : â„)^2 = (1/((n ! : â„•) : â„))^2 := by
    rw [div_pow, one_pow]
  have hneg : -1/((n ! : â„•) : â„) = -(1/((n ! : â„•) : â„)) := by rw [neg_div]
  rw [hsq, hneg]
  generalize 1/((n ! : â„•) : â„) = a at *
  constructor
  Â· rintro âŸ¨âŸ¨hx0, hâŸ©, hnotâŸ©
    rcases mul_eq_zero.mp h with h1 | h1
    Â· have : (x - a) * (x + a) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp this with h3 | h3
      Â· left; linarith
      Â· right; linarith
    Â· obtain âŸ¨k, hk, hk0âŸ© := Finset.prod_eq_zero_iff.mp h1
      rw [Finset.mem_Icc] at hk
      exfalso
      apply hnot
      refine âŸ¨k, hk.1, hk.2, ?_âŸ©
      have : (x - k) * (x + k) = 0 := by linear_combination hk0
      rcases mul_eq_zero.mp this with h3 | h3
      Â· left; linarith
      Â· right; linarith
  Â· intro h
    refine âŸ¨âŸ¨?_, ?_âŸ©, ?_âŸ©
    Â· rcases h with h | h
      Â· rw [h]; exact hpos'.ne'
      Â· rw [h]; exact (neg_lt_zero.mpr hpos').ne
    Â· have : x^2 - a^2 = 0 := by
        rcases h with h | h <;> rw [h] <;> ring
      rw [this, zero_mul]
    Â· rintro âŸ¨k, hk, _, hxâŸ©
      have : (1:â„) â‰¤ k := by exact_mod_cast hk
      rcases h with h | h <;> rcases hx with hx | hx <;> linarith

theorem putnam_2023_a2
    (n : â„•)
    (hn : n > 0 âˆ§ Even n)
    (p : Polynomial â„)
    (hp : Polynomial.Monic p âˆ§ p.degree = 2*n)
    (S : Set â„)
    (hS : S = {x : â„ | âˆƒ k : â„¤, x = k âˆ§ 1 â‰¤ |k| âˆ§ |k| â‰¤ n})
    (hpinv : âˆ€ k âˆˆ S, p.eval (1/k) = k^2)
    : {x : â„ | x â‰  0 âˆ§ p.eval (1/x) = x^2} \ S = putnam_2023_a2_solution n := by
  obtain âŸ¨Q, hQm, hQd, hQc, hQ0, hQevâŸ© := rev_poly n p hp
  have hroots : âˆ€ k : â„•, 1 â‰¤ k â†’ k â‰¤ n â†’ Q.eval (k:â„) = 0 âˆ§ Q.eval (-(k:â„)) = 0 := by
    intro k hk1 hkn
    have hkpos : (k:â„) â‰  0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : (k:â„) âˆˆ S := by
      rw [hS]; exact (mem_S_iff n _).2 âŸ¨k, hk1, hkn, Or.inl rflâŸ©
    have h2 : (-(k:â„)) âˆˆ S := by
      rw [hS]; exact (mem_S_iff n _).2 âŸ¨k, hk1, hkn, Or.inr rflâŸ©
    constructor
    Â· rw [hQev _ hkpos, hpinv _ h1]; ring
    Â· rw [hQev _ (neg_ne_zero.mpr hkpos), hpinv _ h2]; ring
  obtain âŸ¨c, hcâŸ© := factor n Q hQm hQd hQc hroots
  have hF : ((n ! : â„•) : â„)^2 â‰  0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hc' : c = -1 / ((n ! : â„•) : â„)^2 := by
    have h0 := hc 0
    rw [hQ0, prod_at_zero n hn.2] at h0
    rw [eq_div_iff hF]
    linear_combination -h0
  subst hc'
  have key : âˆ€ x : â„, x â‰  0 â†’ (p.eval (1/x) = x^2 â†”
      (x^2 - 1/((n ! : â„•) : â„)^2) * âˆ k âˆˆ Finset.Icc 1 n, (x^2 - (k:â„)^2) = 0) := by
    intro x hx
    have hx' : x^(2*n) â‰  0 := pow_ne_zero _ hx
    have h := hc x
    rw [hQev x hx] at h
    have e : (x^2 - 1/((n ! : â„•) : â„)^2) * âˆ k âˆˆ Finset.Icc 1 n, (x^2 - (k:â„)^2)
        = x^(2*n) * (x^2 - p.eval (1/x)) := by
      linear_combination -h
    rw [e]
    constructor
    Â· intro h'
      rw [h', sub_self, mul_zero]
    Â· intro h'
      have h2 : x^(2*n) * (x^2 - p.eval (1/x)) = x^(2*n) * 0 := by
        rw [mul_zero]; exact h'
      have h3 := mul_left_cancelâ‚€ hx' h2
      linarith
  ext x
  have hSx : x âˆˆ S â†” âˆƒ k : â„•, 1 â‰¤ k âˆ§ k â‰¤ n âˆ§ (x = k âˆ¨ x = -k) := by
    rw [hS]; exact mem_S_iff n x
  simp only [Set.mem_diff, Set.mem_setOf_eq, putnam_2023_a2_solution, Set.mem_insert_iff,
    Set.mem_singleton_iff, hSx]
  rw [â† final_iff n hn x]
  constructor
  Â· rintro âŸ¨âŸ¨hx, hâŸ©, hnsâŸ©; exact âŸ¨âŸ¨hx, (key x hx).1 hâŸ©, hnsâŸ©
  Â· rintro âŸ¨âŸ¨hx, hâŸ©, hnsâŸ©; exact âŸ¨âŸ¨hx, (key x hx).2 hâŸ©, hnsâŸ©

#print axioms putnam_2023_a2
