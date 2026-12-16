import Mathlib

-- The answer below is PutnamBench's reference answer, given to the prover.
noncomputable abbrev putnam_2018_a3_solution : ℝ := 480/49
/--
Determine the greatest possible value of $\sum_{i=1}^{10} \cos(3x_i)$ for real numbers $x_1, x_2, \ldots, x_{10}$ satisfying $\sum_{i=1}^{10} \cos(x_i) = 0$.
-/
lemma cube_le_self (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ^ 3 ≤ t := by
  have h2 : t ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h2)]

lemma power_mean_cube (s : Finset (Fin 10)) (a : Fin 10 → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i) ^ 3 ≤ (s.card : ℝ) ^ 2 * ∑ i ∈ s, a i ^ 3 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hc : (0:ℝ) < s.card := by exact_mod_cast hne.card_pos
    have hS : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (∑ i ∈ s, a i) / s.card := ⟨_, rfl⟩
    have hm0 : 0 ≤ m := by rw [hm]; exact div_nonneg hS hc.le
    have hSm : ∑ i ∈ s, a i = m * s.card := by
      rw [hm]; field_simp
    have key : ∀ i ∈ s, 3 * m ^ 2 * a i - 2 * m ^ 3 ≤ a i ^ 3 := by
      intro i hi
      have h0 := ha i hi
      nlinarith [mul_nonneg (sq_nonneg (a i - m)) (by linarith : 0 ≤ a i + 2 * m)]
    have hsum := Finset.sum_le_sum key
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hSm] at hsum
    rw [hSm]
    have h2 := mul_le_mul_of_nonneg_left hsum (sq_nonneg (s.card : ℝ))
    nlinarith [h2]

lemma real_bound (m : ℕ) (S : ℝ) (hm : m ≤ 10) (hS0 : 0 ≤ S) (hSm : S ≤ m)
    (hS10 : S ≤ 10 - m) : (m : ℝ) ^ 2 * S - S ^ 3 ≤ 120 / 49 * (m : ℝ) ^ 2 := by
  by_cases h : m = 7
  · subst h
    push_cast at hS10 hSm ⊢
    have h3 : S ≤ 3 := by linarith
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h3) (by linarith : (0:ℝ) ≤ S + 8)) (by linarith : (0:ℝ) ≤ 5 - S)]
  · interval_cases m
    all_goals first
      | exact absurd rfl h
      | (push_cast at hSm hS10 ⊢
         nlinarith [mul_nonneg hS0 (sq_nonneg (S - 3)), pow_nonneg hS0 3, mul_nonneg hS0 hS0])

lemma exists_attaining : ∃ x : Fin 10 → ℝ,
    ∑ i, Real.cos (x i) = 0 ∧ ∑ i, Real.cos (3 * x i) = 480 / 49 := by
  have hc : Real.cos (Real.arccos (-3/7)) = -3/7 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have h3 : Real.cos (3 * Real.arccos (-3/7)) = 333/343 := by
    rw [Real.cos_three_mul, hc]; norm_num
  refine ⟨![0,0,0,Real.arccos (-3/7),Real.arccos (-3/7),Real.arccos (-3/7),
    Real.arccos (-3/7),Real.arccos (-3/7),Real.arccos (-3/7),Real.arccos (-3/7)], ?_, ?_⟩
  · simp [Fin.sum_univ_succ, hc] <;> norm_num
  · simp [Fin.sum_univ_succ, h3] <;> norm_num

theorem putnam_2018_a3 :
    IsGreatest
      {∑ i, Real.cos (3 * x i) | (x : Fin 10 → ℝ) (hx : ∑ i, Real.cos (x i) = 0)}
      putnam_2018_a3_solution := by
  constructor
  · obtain ⟨x, hx, hs⟩ := exists_attaining
    exact ⟨x, hx, hs⟩
  · rintro y ⟨x, hx, rfl⟩
    have h3 : ∑ i, Real.cos (3 * x i) =
        4 * ∑ i, Real.cos (x i) ^ 3 - 3 * ∑ i, Real.cos (x i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Real.cos_three_mul _
    have key : ∀ c : Fin 10 → ℝ, (∀ i, -1 ≤ c i) → (∀ i, c i ≤ 1) →
        ∑ i, c i = 0 → ∑ i, c i ^ 3 ≤ 120 / 49 := by
      intro c h1 h2 h0
      classical
      let N : Finset (Fin 10) := Finset.univ.filter (fun i => c i < 0)
      have hNneg : ∀ i ∈ N, c i < 0 := fun i hi => (Finset.mem_filter.mp hi).2
      have hPnn : ∀ i ∈ Nᶜ, 0 ≤ c i := fun i hi => by
        rw [Finset.mem_compl] at hi
        exact not_lt.mp fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hNle : N.card ≤ 10 := by simpa using Finset.card_le_univ N
      have hcomp : ((Nᶜ).card : ℝ) = 10 - N.card := by
        simp [Finset.card_compl, Nat.cast_sub hNle]
      obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ Nᶜ, c i := ⟨_, rfl⟩
      have hsp := Finset.sum_add_sum_compl N c
      have hNS : ∑ i ∈ N, c i = -S := by linarith
      have hS0 : 0 ≤ S := by rw [hS]; exact Finset.sum_nonneg hPnn
      have hSm : S ≤ N.card := by
        have : ∑ i ∈ N, (-c i) ≤ ∑ i ∈ N, (1:ℝ) :=
          Finset.sum_le_sum fun i _ => by linarith [h1 i]
        rw [Finset.sum_neg_distrib, hNS, Finset.sum_const, nsmul_eq_mul, mul_one] at this
        linarith
      have hSP : S ≤ 10 - N.card := by
        have : ∑ i ∈ Nᶜ, c i ≤ ∑ i ∈ Nᶜ, (1:ℝ) := Finset.sum_le_sum fun i _ => h2 i
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcomp, ← hS] at this
        exact this
      have hA : ∑ i ∈ Nᶜ, c i ^ 3 ≤ S := by
        rw [hS]; exact Finset.sum_le_sum fun i hi => cube_le_self _ (hPnn i hi) (h2 i)
      have hB : ∑ i ∈ N, c i ^ 3 ≤ 0 := Finset.sum_nonpos fun i hi => by
        have := hNneg i hi; nlinarith [sq_nonneg (c i)]
      have hneg3 : ∑ i ∈ N, (-c i) ^ 3 = -∑ i ∈ N, c i ^ 3 := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      have hpm := power_mean_cube N (fun i => -c i) (fun i hi => by linarith [hNneg i hi])
      simp only [Finset.sum_neg_distrib, hNS, neg_neg] at hpm
      rw [hneg3] at hpm
      have hR := real_bound N.card S hNle hS0 hSm hSP
      rw [← Finset.sum_add_sum_compl N]
      rcases Nat.eq_zero_or_pos N.card with h | h
      · have : (N.card : ℝ) = 0 := by exact_mod_cast h
        linarith
      · have hm0 : (0:ℝ) < N.card := by exact_mod_cast h
        have hm : (0:ℝ) < (N.card : ℝ) ^ 2 := pow_pos hm0 2
        have key2 : (N.card : ℝ) ^ 2 * (∑ i ∈ N, c i ^ 3 + ∑ i ∈ Nᶜ, c i ^ 3)
            ≤ (N.card : ℝ) ^ 2 * (120 / 49) := by
          nlinarith [mul_le_mul_of_nonneg_left hA hm.le]
        exact le_of_mul_le_mul_left key2 hm
    have hb : ∑ i, Real.cos (x i) ^ 3 ≤ 120 / 49 :=
      key (fun i => Real.cos (x i)) (fun i => Real.neg_one_le_cos _)
        (fun i => Real.cos_le_one _) hx
    rw [h3, hx]
    show _ ≤ (480 / 49 : ℝ)
    linarith

#print axioms putnam_2018_a3
