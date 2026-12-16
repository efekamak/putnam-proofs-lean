import Mathlib

open Real

-- The answer below is PutnamBench's reference answer, given to the prover.
noncomputable abbrev putnam_2025_a2_solution : ℝ × ℝ := (1 / π, 4 / π ^ 2)

/--
Find the largest real number $a$ and the smallest real number $b$ such that
$$ax(\pi - x) \le \sin x \le bx(\pi - x)$$
for all $x$ in the interval $[0, \pi]$.
-/
lemma sin_lower_bound :
    ∀ x ∈ Set.Icc (0:ℝ) π, 1 / π * x * (π - x) ≤ sin x := by
  have key : ∀ y : ℝ, 0 ≤ y → y - y^3/6 ≤ sin y := by
    intro y hy
    have hm : Monotone (fun t : ℝ => sin t - t + t^3/6) := by
      apply monotone_of_hasDerivAt_nonneg (f' := fun t => cos t - 1 + t^2/2)
      · intro t
        have h := ((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).add
          ((hasDerivAt_pow 3 t).div_const 6)
        exact h.congr_deriv (by norm_num; try ring)
      · intro t
        have := Real.one_sub_sq_div_two_le_cos (x := t)
        simp only [Pi.zero_apply]
        linarith
    have := hm hy
    simp at this
    linarith
  have half : ∀ y : ℝ, 0 ≤ y → y ≤ π / 2 → 1 / π * y * (π - y) ≤ sin y := by
    intro y hy hy2
    have hp := Real.pi_pos
    have hp2 := Real.pi_lt_d2
    have h1 : 1 / π * y * (π - y) = y - y^2/π := by
      field_simp
    have h2 : y * π ≤ 6 := by nlinarith
    have h3 : y^3/6 ≤ y^2/π := by
      rw [div_le_div_iff₀ (by norm_num) hp]
      nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.2 h2)]
    have := key y hy
    rw [h1]
    linarith
  intro x hx
  obtain ⟨h0, h1⟩ := hx
  rcases le_total x (π / 2) with h | h
  · exact half x h0 h
  · have := half (π - x) (by linarith) (by linarith)
    rw [Real.sin_pi_sub] at this
    have e : 1 / π * (π - x) * (π - (π - x)) = 1 / π * x * (π - x) := by ring
    linarith

lemma sin_lower_optimal (a' : ℝ)
    (h : ∀ x ∈ Set.Icc (0:ℝ) π, a' * x * (π - x) ≤ sin x) :
    a' ≤ 1 / π := by
  by_contra hc
  push_neg at hc
  have hπ := Real.pi_pos
  have h1 : 1 < a' * π := by
    rw [div_lt_iff₀ hπ] at hc
    linarith
  have ha : 0 < a' := by
    have : 0 < 1 / π := by positivity
    linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (a' * π - 1) / (2 * a') := ⟨_, rfl⟩
  have h2 : x * (2 * a') = a' * π - 1 := by
    rw [hx]
    exact div_mul_cancel₀ _ (by positivity)
  have hx0 : 0 < x := by
    rw [hx]
    exact div_pos (by linarith) (by linarith)
  have hxπ : x ≤ π := by
    rw [hx, div_le_iff₀ (by linarith)]
    nlinarith
  have key : a' * (π - x) = (a' * π + 1) / 2 := by
    linear_combination (-1/2 : ℝ) * h2
  have hs := h x ⟨hx0.le, hxπ⟩
  have hsin := Real.sin_le hx0.le
  have e : a' * x * (π - x) = x * (a' * (π - x)) := by ring
  rw [e, key] at hs
  nlinarith [mul_pos hx0 (sub_pos.mpr h1)]

lemma sin_upper_bound :
    ∀ x ∈ Set.Icc (0:ℝ) π, sin x ≤ 4 / π ^ 2 * x * (π - x) := by
  intro x hx
  obtain ⟨h0, h1⟩ := hx
  have hpi := pi_pos
  set t := |π/2 - x| with ht
  have ht0 : 0 ≤ t := abs_nonneg _
  have ht1 : t ≤ π/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsin : sin x = cos t := by rw [ht, cos_abs, cos_pi_div_two_sub]
  have hsq : t^2 = (π/2 - x)^2 := sq_abs _
  have key : √2 * t / π ≤ sin (t/2) := by
    have hb0 : 0 ≤ 2*t/π := div_nonneg (by linarith) hpi.le
    have ha0 : 0 ≤ 1 - 2*t/π := by
      rw [sub_nonneg, div_le_one hpi]; linarith
    have hcc : ConcaveOn ℝ (Set.Icc 0 π) sin := strictConcaveOn_sin_Icc.concaveOn
    have hc := hcc.2
      (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_refl _, hpi.le⟩)
      (show π/4 ∈ Set.Icc 0 π from ⟨by positivity, by linarith⟩)
      ha0 hb0 (show (1 - 2*t/π) + 2*t/π = 1 by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, sin_zero, sin_pi_div_four] at hc
    have e : 2*t/π * (π/4) = t/2 := by
      field_simp
      try ring
    rw [e] at hc
    have e2 : 2*t/π * (√2/2) = √2 * t/π := by ring
    linarith
  have h2 : cos t = 1 - 2 * sin (t/2)^2 := by
    have a1 := cos_two_mul' (t/2)
    have a2 := sin_sq_add_cos_sq (t/2)
    rw [show 2*(t/2) = t by ring] at a1
    linarith
  have h3 : (√2 * t/π)^2 ≤ sin (t/2)^2 :=
    pow_le_pow_left₀ (div_nonneg (mul_nonneg (sqrt_nonneg _) ht0) hpi.le) key 2
  have h4 : (√2 * t/π)^2 = 2*t^2/π^2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  have h5 : 4/π^2 * x * (π - x) = 1 - 4*t^2/π^2 := by
    rw [hsq]
    field_simp
    try ring
  have h6 : 4*t^2/π^2 = 2*(2*t^2/π^2) := by ring
  rw [hsin, h2, h5]
  linarith

lemma sin_upper_optimal (b' : ℝ)
    (h : ∀ x ∈ Set.Icc (0:ℝ) π, sin x ≤ b' * x * (π - x)) :
    4 / π ^ 2 ≤ b' := by
  have hp := Real.pi_pos
  have h1 := h (π / 2) ⟨by linarith, by linarith⟩
  rw [Real.sin_pi_div_two] at h1
  have e : b' * (π / 2) * (π - π / 2) = b' * π ^ 2 / 4 := by ring
  rw [e] at h1
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem putnam_2025_a2 (a b : ℝ) :
  ((a, b) = putnam_2025_a2_solution) ↔
  (IsGreatest {a' : ℝ | ∀ x ∈ Set.Icc 0 π, a' * x * (π - x) ≤ sin x} a ∧
   IsLeast {b' : ℝ | ∀ x ∈ Set.Icc 0 π, sin x ≤ b' * x * (π - x)} b) := by
  have hA : IsGreatest {a' : ℝ | ∀ x ∈ Set.Icc 0 π, a' * x * (π - x) ≤ sin x} (1 / π) :=
    ⟨sin_lower_bound, fun a' ha' => sin_lower_optimal a' ha'⟩
  have hB : IsLeast {b' : ℝ | ∀ x ∈ Set.Icc 0 π, sin x ≤ b' * x * (π - x)} (4 / π ^ 2) :=
    ⟨sin_upper_bound, fun b' hb' => sin_upper_optimal b' hb'⟩
  constructor
  · intro h
    have h' : (a, b) = (1 / π, 4 / π ^ 2) := h
    rw [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨hA, hB⟩
  · rintro ⟨ha, hb⟩
    show (a, b) = (1 / π, 4 / π ^ 2)
    rw [Prod.mk.injEq]
    exact ⟨ha.unique hA, hb.unique hB⟩

#print axioms putnam_2025_a2
