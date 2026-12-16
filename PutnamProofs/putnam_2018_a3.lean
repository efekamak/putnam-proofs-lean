import Mathlib

-- The answer below is PutnamBench's reference answer, given to the prover.
noncomputable abbrev putnam_2018_a3_solution : â„ := 480/49
/--
Determine the greatest possible value of $\sum_{i=1}^{10} \cos(3x_i)$ for real numbers $x_1, x_2, \ldots, x_{10}$ satisfying $\sum_{i=1}^{10} \cos(x_i) = 0$.
-/
lemma cube_le_self (t : â„) (h0 : 0 â‰¤ t) (h1 : t â‰¤ 1) : t ^ 3 â‰¤ t := by
  have h2 : t ^ 2 â‰¤ 1 := by nlinarith
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h2)]

lemma power_mean_cube (s : Finset (Fin 10)) (a : Fin 10 â†’ â„) (ha : âˆ€ i âˆˆ s, 0 â‰¤ a i) :
    (âˆ‘ i âˆˆ s, a i) ^ 3 â‰¤ (s.card : â„) ^ 2 * âˆ‘ i âˆˆ s, a i ^ 3 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  Â· simp
  Â· have hc : (0:â„) < s.card := by exact_mod_cast hne.card_pos
    have hS : 0 â‰¤ âˆ‘ i âˆˆ s, a i := Finset.sum_nonneg ha
    obtain âŸ¨m, hmâŸ© : âˆƒ m : â„, m = (âˆ‘ i âˆˆ s, a i) / s.card := âŸ¨_, rflâŸ©
    have hm0 : 0 â‰¤ m := by rw [hm]; exact div_nonneg hS hc.le
    have hSm : âˆ‘ i âˆˆ s, a i = m * s.card := by
      rw [hm]; field_simp
    have key : âˆ€ i âˆˆ s, 3 * m ^ 2 * a i - 2 * m ^ 3 â‰¤ a i ^ 3 := by
      intro i hi
      have h0 := ha i hi
      nlinarith [mul_nonneg (sq_nonneg (a i - m)) (by linarith : 0 â‰¤ a i + 2 * m)]
    have hsum := Finset.sum_le_sum key
    rw [Finset.sum_sub_distrib, â† Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hSm] at hsum
    rw [hSm]
    have h2 := mul_le_mul_of_nonneg_left hsum (sq_nonneg (s.card : â„))
    nlinarith [h2]

lemma real_bound (m : â„•) (S : â„) (hm : m â‰¤ 10) (hS0 : 0 â‰¤ S) (hSm : S â‰¤ m)
    (hS10 : S â‰¤ 10 - m) : (m : â„) ^ 2 * S - S ^ 3 â‰¤ 120 / 49 * (m : â„) ^ 2 := by
  by_cases h : m = 7
  Â· subst h
    push_cast at hS10 hSm âŠ¢
    have h3 : S â‰¤ 3 := by linarith
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h3) (by linarith : (0:â„) â‰¤ S + 8)) (by linarith : (0:â„) â‰¤ 5 - S)]
  Â· interval_cases m
    all_goals first
      | exact absurd rfl h
      | (push_cast at hSm hS10 âŠ¢
         nlinarith [mul_nonneg hS0 (sq_nonneg (S - 3)), pow_nonneg hS0 3, mul_nonneg hS0 hS0])

lemma exists_attaining : âˆƒ x : Fin 10 â†’ â„,
    âˆ‘ i, Real.cos (x i) = 0 âˆ§ âˆ‘ i, Real.cos (3 * x i) = 480 / 49 := by
  have hc : Real.cos (Real.arccos (-3/7)) = -3/7 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have h3 : Real.cos (3 * Real.arccos (-3/7)) = 333/343 := by
    rw [Real.cos_three_mul, hc]; norm_num
  refine âŸ¨![0,0,0,Real.arccos (-3/7),Real.arccos (-3/7),Real.arccos (-3/7),
    Real.arccos (-3/7),Real.arccos (-3/7),Real.arccos (-3/7),Real.arccos (-3/7)], ?_, ?_âŸ©
  Â· simp [Fin.sum_univ_succ, hc] <;> norm_num
  Â· simp [Fin.sum_univ_succ, h3] <;> norm_num

theorem putnam_2018_a3 :
    IsGreatest
      {âˆ‘ i, Real.cos (3 * x i) | (x : Fin 10 â†’ â„) (hx : âˆ‘ i, Real.cos (x i) = 0)}
      putnam_2018_a3_solution := by
  constructor
  Â· obtain âŸ¨x, hx, hsâŸ© := exists_attaining
    exact âŸ¨x, hx, hsâŸ©
  Â· rintro y âŸ¨x, hx, rflâŸ©
    have h3 : âˆ‘ i, Real.cos (3 * x i) =
        4 * âˆ‘ i, Real.cos (x i) ^ 3 - 3 * âˆ‘ i, Real.cos (x i) := by
      rw [Finset.mul_sum, Finset.mul_sum, â† Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Real.cos_three_mul _
    have key : âˆ€ c : Fin 10 â†’ â„, (âˆ€ i, -1 â‰¤ c i) â†’ (âˆ€ i, c i â‰¤ 1) â†’
        âˆ‘ i, c i = 0 â†’ âˆ‘ i, c i ^ 3 â‰¤ 120 / 49 := by
      intro c h1 h2 h0
      classical
      let N : Finset (Fin 10) := Finset.univ.filter (fun i => c i < 0)
      have hNneg : âˆ€ i âˆˆ N, c i < 0 := fun i hi => (Finset.mem_filter.mp hi).2
      have hPnn : âˆ€ i âˆˆ Ná¶œ, 0 â‰¤ c i := fun i hi => by
        rw [Finset.mem_compl] at hi
        exact not_lt.mp fun h => hi (Finset.mem_filter.mpr âŸ¨Finset.mem_univ _, hâŸ©)
      have hNle : N.card â‰¤ 10 := by simpa using Finset.card_le_univ N
      have hcomp : ((Ná¶œ).card : â„) = 10 - N.card := by
        simp [Finset.card_compl, Nat.cast_sub hNle]
      obtain âŸ¨S, hSâŸ© : âˆƒ S, S = âˆ‘ i âˆˆ Ná¶œ, c i := âŸ¨_, rflâŸ©
      have hsp := Finset.sum_add_sum_compl N c
      have hNS : âˆ‘ i âˆˆ N, c i = -S := by linarith
      have hS0 : 0 â‰¤ S := by rw [hS]; exact Finset.sum_nonneg hPnn
      have hSm : S â‰¤ N.card := by
        have : âˆ‘ i âˆˆ N, (-c i) â‰¤ âˆ‘ i âˆˆ N, (1:â„) :=
          Finset.sum_le_sum fun i _ => by linarith [h1 i]
        rw [Finset.sum_neg_distrib, hNS, Finset.sum_const, nsmul_eq_mul, mul_one] at this
        linarith
      have hSP : S â‰¤ 10 - N.card := by
        have : âˆ‘ i âˆˆ Ná¶œ, c i â‰¤ âˆ‘ i âˆˆ Ná¶œ, (1:â„) := Finset.sum_le_sum fun i _ => h2 i
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcomp, â† hS] at this
        exact this
      have hA : âˆ‘ i âˆˆ Ná¶œ, c i ^ 3 â‰¤ S := by
        rw [hS]; exact Finset.sum_le_sum fun i hi => cube_le_self _ (hPnn i hi) (h2 i)
      have hB : âˆ‘ i âˆˆ N, c i ^ 3 â‰¤ 0 := Finset.sum_nonpos fun i hi => by
        have := hNneg i hi; nlinarith [sq_nonneg (c i)]
      have hneg3 : âˆ‘ i âˆˆ N, (-c i) ^ 3 = -âˆ‘ i âˆˆ N, c i ^ 3 := by
        rw [â† Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      have hpm := power_mean_cube N (fun i => -c i) (fun i hi => by linarith [hNneg i hi])
      simp only [Finset.sum_neg_distrib, hNS, neg_neg] at hpm
      rw [hneg3] at hpm
      have hR := real_bound N.card S hNle hS0 hSm hSP
      rw [â† Finset.sum_add_sum_compl N]
      rcases Nat.eq_zero_or_pos N.card with h | h
      Â· have : (N.card : â„) = 0 := by exact_mod_cast h
        linarith
      Â· have hm0 : (0:â„) < N.card := by exact_mod_cast h
        have hm : (0:â„) < (N.card : â„) ^ 2 := pow_pos hm0 2
        have key2 : (N.card : â„) ^ 2 * (âˆ‘ i âˆˆ N, c i ^ 3 + âˆ‘ i âˆˆ Ná¶œ, c i ^ 3)
            â‰¤ (N.card : â„) ^ 2 * (120 / 49) := by
          nlinarith [mul_le_mul_of_nonneg_left hA hm.le]
        exact le_of_mul_le_mul_left key2 hm
    have hb : âˆ‘ i, Real.cos (x i) ^ 3 â‰¤ 120 / 49 :=
      key (fun i => Real.cos (x i)) (fun i => Real.neg_one_le_cos _)
        (fun i => Real.cos_le_one _) hx
    rw [h3, hx]
    show _ â‰¤ (480 / 49 : â„)
    linarith

#print axioms putnam_2018_a3
