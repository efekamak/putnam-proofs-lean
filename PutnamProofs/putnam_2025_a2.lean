import Mathlib

open Real

-- The answer below is PutnamBench's reference answer, given to the prover.
noncomputable abbrev putnam_2025_a2_solution : â„ Ã— â„ := (1 / Ï€, 4 / Ï€ ^ 2)

/--
Find the largest real number $a$ and the smallest real number $b$ such that
$$ax(\pi - x) \le \sin x \le bx(\pi - x)$$
for all $x$ in the interval $[0, \pi]$.
-/
lemma sin_lower_bound :
    âˆ€ x âˆˆ Set.Icc (0:â„) Ï€, 1 / Ï€ * x * (Ï€ - x) â‰¤ sin x := by
  have key : âˆ€ y : â„, 0 â‰¤ y â†’ y - y^3/6 â‰¤ sin y := by
    intro y hy
    have hm : Monotone (fun t : â„ => sin t - t + t^3/6) := by
      apply monotone_of_hasDerivAt_nonneg (f' := fun t => cos t - 1 + t^2/2)
      Â· intro t
        have h := ((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).add
          ((hasDerivAt_pow 3 t).div_const 6)
        exact h.congr_deriv (by norm_num; try ring)
      Â· intro t
        have := Real.one_sub_sq_div_two_le_cos (x := t)
        simp only [Pi.zero_apply]
        linarith
    have := hm hy
    simp at this
    linarith
  have half : âˆ€ y : â„, 0 â‰¤ y â†’ y â‰¤ Ï€ / 2 â†’ 1 / Ï€ * y * (Ï€ - y) â‰¤ sin y := by
    intro y hy hy2
    have hp := Real.pi_pos
    have hp2 := Real.pi_lt_d2
    have h1 : 1 / Ï€ * y * (Ï€ - y) = y - y^2/Ï€ := by
      field_simp
    have h2 : y * Ï€ â‰¤ 6 := by nlinarith
    have h3 : y^3/6 â‰¤ y^2/Ï€ := by
      rw [div_le_div_iffâ‚€ (by norm_num) hp]
      nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.2 h2)]
    have := key y hy
    rw [h1]
    linarith
  intro x hx
  obtain âŸ¨h0, h1âŸ© := hx
  rcases le_total x (Ï€ / 2) with h | h
  Â· exact half x h0 h
  Â· have := half (Ï€ - x) (by linarith) (by linarith)
    rw [Real.sin_pi_sub] at this
    have e : 1 / Ï€ * (Ï€ - x) * (Ï€ - (Ï€ - x)) = 1 / Ï€ * x * (Ï€ - x) := by ring
    linarith

lemma sin_lower_optimal (a' : â„)
    (h : âˆ€ x âˆˆ Set.Icc (0:â„) Ï€, a' * x * (Ï€ - x) â‰¤ sin x) :
    a' â‰¤ 1 / Ï€ := by
  by_contra hc
  push_neg at hc
  have hÏ€ := Real.pi_pos
  have h1 : 1 < a' * Ï€ := by
    rw [div_lt_iffâ‚€ hÏ€] at hc
    linarith
  have ha : 0 < a' := by
    have : 0 < 1 / Ï€ := by positivity
    linarith
  obtain âŸ¨x, hxâŸ© : âˆƒ x : â„, x = (a' * Ï€ - 1) / (2 * a') := âŸ¨_, rflâŸ©
  have h2 : x * (2 * a') = a' * Ï€ - 1 := by
    rw [hx]
    exact div_mul_cancelâ‚€ _ (by positivity)
  have hx0 : 0 < x := by
    rw [hx]
    exact div_pos (by linarith) (by linarith)
  have hxÏ€ : x â‰¤ Ï€ := by
    rw [hx, div_le_iffâ‚€ (by linarith)]
    nlinarith
  have key : a' * (Ï€ - x) = (a' * Ï€ + 1) / 2 := by
    linear_combination (-1/2 : â„) * h2
  have hs := h x âŸ¨hx0.le, hxÏ€âŸ©
  have hsin := Real.sin_le hx0.le
  have e : a' * x * (Ï€ - x) = x * (a' * (Ï€ - x)) := by ring
  rw [e, key] at hs
  nlinarith [mul_pos hx0 (sub_pos.mpr h1)]

lemma sin_upper_bound :
    âˆ€ x âˆˆ Set.Icc (0:â„) Ï€, sin x â‰¤ 4 / Ï€ ^ 2 * x * (Ï€ - x) := by
  intro x hx
  obtain âŸ¨h0, h1âŸ© := hx
  have hpi := pi_pos
  set t := |Ï€/2 - x| with ht
  have ht0 : 0 â‰¤ t := abs_nonneg _
  have ht1 : t â‰¤ Ï€/2 := abs_le.mpr âŸ¨by linarith, by linarithâŸ©
  have hsin : sin x = cos t := by rw [ht, cos_abs, cos_pi_div_two_sub]
  have hsq : t^2 = (Ï€/2 - x)^2 := sq_abs _
  have key : âˆš2 * t / Ï€ â‰¤ sin (t/2) := by
    have hb0 : 0 â‰¤ 2*t/Ï€ := div_nonneg (by linarith) hpi.le
    have ha0 : 0 â‰¤ 1 - 2*t/Ï€ := by
      rw [sub_nonneg, div_le_one hpi]; linarith
    have hcc : ConcaveOn â„ (Set.Icc 0 Ï€) sin := strictConcaveOn_sin_Icc.concaveOn
    have hc := hcc.2
      (show (0:â„) âˆˆ Set.Icc 0 Ï€ from âŸ¨le_refl _, hpi.leâŸ©)
      (show Ï€/4 âˆˆ Set.Icc 0 Ï€ from âŸ¨by positivity, by linarithâŸ©)
      ha0 hb0 (show (1 - 2*t/Ï€) + 2*t/Ï€ = 1 by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, sin_zero, sin_pi_div_four] at hc
    have e : 2*t/Ï€ * (Ï€/4) = t/2 := by
      field_simp
      try ring
    rw [e] at hc
    have e2 : 2*t/Ï€ * (âˆš2/2) = âˆš2 * t/Ï€ := by ring
    linarith
  have h2 : cos t = 1 - 2 * sin (t/2)^2 := by
    have a1 := cos_two_mul' (t/2)
    have a2 := sin_sq_add_cos_sq (t/2)
    rw [show 2*(t/2) = t by ring] at a1
    linarith
  have h3 : (âˆš2 * t/Ï€)^2 â‰¤ sin (t/2)^2 :=
    pow_le_pow_leftâ‚€ (div_nonneg (mul_nonneg (sqrt_nonneg _) ht0) hpi.le) key 2
  have h4 : (âˆš2 * t/Ï€)^2 = 2*t^2/Ï€^2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  have h5 : 4/Ï€^2 * x * (Ï€ - x) = 1 - 4*t^2/Ï€^2 := by
    rw [hsq]
    field_simp
    try ring
  have h6 : 4*t^2/Ï€^2 = 2*(2*t^2/Ï€^2) := by ring
  rw [hsin, h2, h5]
  linarith

lemma sin_upper_optimal (b' : â„)
    (h : âˆ€ x âˆˆ Set.Icc (0:â„) Ï€, sin x â‰¤ b' * x * (Ï€ - x)) :
    4 / Ï€ ^ 2 â‰¤ b' := by
  have hp := Real.pi_pos
  have h1 := h (Ï€ / 2) âŸ¨by linarith, by linarithâŸ©
  rw [Real.sin_pi_div_two] at h1
  have e : b' * (Ï€ / 2) * (Ï€ - Ï€ / 2) = b' * Ï€ ^ 2 / 4 := by ring
  rw [e] at h1
  rw [div_le_iffâ‚€ (by positivity)]
  linarith

theorem putnam_2025_a2 (a b : â„) :
  ((a, b) = putnam_2025_a2_solution) â†”
  (IsGreatest {a' : â„ | âˆ€ x âˆˆ Set.Icc 0 Ï€, a' * x * (Ï€ - x) â‰¤ sin x} a âˆ§
   IsLeast {b' : â„ | âˆ€ x âˆˆ Set.Icc 0 Ï€, sin x â‰¤ b' * x * (Ï€ - x)} b) := by
  have hA : IsGreatest {a' : â„ | âˆ€ x âˆˆ Set.Icc 0 Ï€, a' * x * (Ï€ - x) â‰¤ sin x} (1 / Ï€) :=
    âŸ¨sin_lower_bound, fun a' ha' => sin_lower_optimal a' ha'âŸ©
  have hB : IsLeast {b' : â„ | âˆ€ x âˆˆ Set.Icc 0 Ï€, sin x â‰¤ b' * x * (Ï€ - x)} (4 / Ï€ ^ 2) :=
    âŸ¨sin_upper_bound, fun b' hb' => sin_upper_optimal b' hb'âŸ©
  constructor
  Â· intro h
    have h' : (a, b) = (1 / Ï€, 4 / Ï€ ^ 2) := h
    rw [Prod.mk.injEq] at h'
    obtain âŸ¨rfl, rflâŸ© := h'
    exact âŸ¨hA, hBâŸ©
  Â· rintro âŸ¨ha, hbâŸ©
    show (a, b) = (1 / Ï€, 4 / Ï€ ^ 2)
    rw [Prod.mk.injEq]
    exact âŸ¨ha.unique hA, hb.unique hBâŸ©

#print axioms putnam_2025_a2
