import Mathlib

open Set Nat Function

/--
Suppose that $f: [0,1] \to \mathbb{R}$ has a continuous derivative and that $\int_0^1 f(x)\,dx = 0$. Prove that for every $\alpha \in (0,1)$,
\[
\left| \int_0^\alpha f(x)\,dx \right| \leq \frac{1}{8} \max_{0 \leq x
\leq 1} |f'(x)|.
\]
-/
lemma ibp_left (f : â„ â†’ â„) (hf : ContDiffOn â„ 1 f (Icc 0 1)) (Î± : â„)
    (h0 : 0 < Î±) (h1 : Î± < 1) :
    âˆ« x in (0)..Î±, f x = Î± * f Î± - âˆ« x in (0)..Î±, x * deriv f x := by
  have hcont : ContinuousOn f (Icc 0 Î±) :=
    hf.continuousOn.mono (Icc_subset_Icc le_rfl h1.le)
  have hd : âˆ€ x âˆˆ Ioo 0 Î±, HasDerivAt f (deriv f x) x := by
    intro x hx
    have : DifferentiableAt â„ f x :=
      (hf.differentiableOn (by norm_num)).differentiableAt
        (Icc_mem_nhds hx.1 (hx.2.trans h1))
    exact this.hasDerivAt
  have hc : ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc one_pos) le_rfl
  have hg : IntervalIntegrable (fun x => x * derivWithin f (Icc 0 1) x)
      MeasureTheory.volume 0 Î± := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h0.le]
    exact continuousOn_id.mul (hc.mono (Icc_subset_Icc le_rfl h1.le))
  have hint2 : IntervalIntegrable (fun x => x * deriv f x)
      MeasureTheory.volume 0 Î± := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le h0.le).2
    apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le h0.le).1 hg).congr_fun
      _ measurableSet_Ioo
    intro x hx
    simp only
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 (hx.2.trans h1))]
  have hfi : IntervalIntegrable f MeasureTheory.volume 0 Î± := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h0.le]
    exact hcont
  have key : âˆ« x in (0)..Î±, (f x + x * deriv f x) = Î± * f Î± - 0 * f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0.le
      (f := fun x => x * f x) (continuousOn_id.mul hcont)
      (fun x hx => ((hasDerivAt_id' x).mul (hd x hx)).congr_deriv (by ring))
      (hfi.add hint2)
  rw [intervalIntegral.integral_add hfi hint2] at key
  linarith

lemma ibp_right (f : â„ â†’ â„) (hf : ContDiffOn â„ 1 f (Icc 0 1)) (Î± : â„)
    (h0 : 0 < Î±) (h1 : Î± < 1) :
    âˆ« x in Î±..1, f x = (1 - Î±) * f Î± - âˆ« x in Î±..1, (x - 1) * deriv f x := by
  have hsub : uIcc Î± 1 âŠ† Icc (0:â„) 1 := by
    rw [uIcc_of_le h1.le]; exact Icc_subset_Icc h0.le le_rfl
  have hc : ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc one_pos) le_rfl
  have hint : IntervalIntegrable (deriv f) MeasureTheory.volume Î± 1 := by
    have h : IntervalIntegrable (derivWithin f (Icc 0 1)) MeasureTheory.volume Î± 1 :=
      (hc.mono hsub).intervalIntegrable
    have hEq : EqOn (derivWithin f (Icc 0 1)) (deriv f) (Ioo Î± 1) := fun x hx =>
      derivWithin_of_mem_nhds (Icc_mem_nhds (h0.trans hx.1) hx.2)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h1.le] at h âŠ¢
    exact h.congr_fun hEq measurableSet_Ioo
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := Î±) (b := 1) (u := fun x => x - 1) (u' := fun _ => (1:â„))
    (v := f) (v' := deriv f)
    (by fun_prop) (hf.continuousOn.mono hsub)
    (fun x _ => (hasDerivAt_id x).sub_const 1)
    (fun x hx => by
      rw [min_eq_left h1.le, max_eq_right h1.le] at hx
      have hmem : Icc (0:â„) 1 âˆˆ nhds x := Icc_mem_nhds (h0.trans hx.1) hx.2
      exact ((hf.differentiableOn (by norm_num) x
        âŸ¨(h0.trans hx.1).le, hx.2.leâŸ©).differentiableAt hmem).hasDerivAt)
    intervalIntegrable_const hint
  simp only [one_mul, sub_self, zero_mul] at key
  rw [key]
  ring

lemma split_integral (f : â„ â†’ â„) (hf : ContDiffOn â„ 1 f (Icc 0 1)) (Î± : â„)
    (h0 : 0 < Î±) (h1 : Î± < 1) :
    âˆ« x in (0)..1, f x = (âˆ« x in (0)..Î±, f x) + âˆ« x in Î±..1, f x := by
  have hc : ContinuousOn f (Icc 0 1) := hf.continuousOn
  have hi1 : IntervalIntegrable f MeasureTheory.volume 0 Î± := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h0.le]
    exact hc.mono (Icc_subset_Icc le_rfl h1.le)
  have hi2 : IntervalIntegrable f MeasureTheory.volume Î± 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h1.le]
    exact hc.mono (Icc_subset_Icc h0.le le_rfl)
  exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm

lemma bound_left (g : â„ â†’ â„) (M Î± : â„) (hÎ± : 0 â‰¤ Î±)
    (hg : âˆ€ x âˆˆ Icc (0 : â„) Î±, |g x| â‰¤ M) :
    |âˆ« x in (0)..Î±, x * g x| â‰¤ M * Î± ^ 2 / 2 := by
  have hb : âˆ€ x âˆˆ Ioc (0 : â„) Î±, â€–x * g xâ€– â‰¤ M * x := by
    intro x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx.1, mul_comm M x]
    exact mul_le_mul_of_nonneg_left (hg x âŸ¨hx.1.le, hx.2âŸ©) hx.1.le
  have hint : IntervalIntegrable (fun x : â„ => M * x) MeasureTheory.volume 0 Î± :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have h := intervalIntegral.norm_integral_le_of_norm_le hÎ±
    (Filter.Eventually.of_forall hb) hint
  have e : âˆ« x in (0 : â„)..Î±, M * x = M * Î± ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [e, Real.norm_eq_abs] at h
  exact h

lemma bound_right (g : â„ â†’ â„) (M Î± : â„) (hÎ± : Î± â‰¤ 1)
    (hg : âˆ€ x âˆˆ Icc Î± (1 : â„), |g x| â‰¤ M) :
    |âˆ« x in Î±..1, (x - 1) * g x| â‰¤ M * (1 - Î±) ^ 2 / 2 := by
  have hint : IntervalIntegrable (fun x : â„ => M * (1 - x)) MeasureTheory.volume Î± 1 :=
    (by fun_prop : Continuous (fun x : â„ => M * (1 - x))).intervalIntegrable _ _
  have h1 : â€–âˆ« x in Î±..1, (x - 1) * g xâ€– â‰¤ âˆ« x in Î±..1, M * (1 - x) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hÎ± ?_ hint
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    have hgx := hg x âŸ¨hx.1.le, hx.2âŸ©
    have hx1 : 0 â‰¤ 1 - x := by linarith [hx.2]
    rw [Real.norm_eq_abs, abs_mul, abs_sub_comm, abs_of_nonneg hx1, mul_comm M]
    exact mul_le_mul_of_nonneg_left hgx hx1
  have h2 : âˆ« x in Î±..1, M * (1 - x) = M * (1 - Î±) ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  rw [â† Real.norm_eq_abs, â† h2]
  exact h1

theorem putnam_2007_b2
    (f : â„ â†’ â„)
    (hf : ContDiffOn â„ 1 f (Icc 0 1))
    (hfint : âˆ« x in (0)..1, f x = 0)
    (max : â„)
    (heqmax : âˆƒ x âˆˆ Icc (0 : â„) 1, |deriv f x| = max)
    (hmaxub : âˆ€ x âˆˆ Icc (0 : â„) 1, |deriv f x| â‰¤ max)
    : (âˆ€ Î± âˆˆ (Ioo (0 : â„) 1), |âˆ« x in (0)..Î±, f x| â‰¤ (1 / 8) * max) := by
  intro Î± hÎ±
  obtain âŸ¨hÎ±0, hÎ±1âŸ© := hÎ±
  have hM : 0 â‰¤ max := by
    obtain âŸ¨x, _, hx'âŸ© := heqmax
    rw [â† hx']
    exact abs_nonneg _
  have hsum := hfint
  rw [split_integral f hf Î± hÎ±0 hÎ±1] at hsum
  have hA := ibp_left f hf Î± hÎ±0 hÎ±1
  have hB := ibp_right f hf Î± hÎ±0 hÎ±1
  have hS : âˆ« x in (0)..Î±, f x =
      -(1 - Î±) * (âˆ« x in (0)..Î±, x * deriv f x)
        + Î± * (âˆ« x in Î±..1, (x - 1) * deriv f x) := by
    linear_combination (1 - Î±) * hA + (-Î±) * hB + Î± * hsum
  have h1 := bound_left (deriv f) max Î± hÎ±0.le
    (fun x hx => hmaxub x âŸ¨hx.1, hx.2.trans hÎ±1.leâŸ©)
  have h2 := bound_right (deriv f) max Î± hÎ±1.le
    (fun x hx => hmaxub x âŸ¨hÎ±0.le.trans hx.1, hx.2âŸ©)
  rw [hS]
  calc |-(1 - Î±) * (âˆ« x in (0)..Î±, x * deriv f x)
          + Î± * (âˆ« x in Î±..1, (x - 1) * deriv f x)|
      â‰¤ |-(1 - Î±) * (âˆ« x in (0)..Î±, x * deriv f x)|
          + |Î± * (âˆ« x in Î±..1, (x - 1) * deriv f x)| := abs_add_le _ _
    _ = (1 - Î±) * |âˆ« x in (0)..Î±, x * deriv f x|
          + Î± * |âˆ« x in Î±..1, (x - 1) * deriv f x| := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by linarith : (0 : â„) < 1 - Î±),
          abs_of_pos hÎ±0]
    _ â‰¤ (1 - Î±) * (max * Î± ^ 2 / 2) + Î± * (max * (1 - Î±) ^ 2 / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith))
          (mul_le_mul_of_nonneg_left h2 hÎ±0.le)
    _ â‰¤ 1 / 8 * max := by
        nlinarith [mul_nonneg hM (sq_nonneg (Î± - 1 / 2))]

#print axioms putnam_2007_b2
