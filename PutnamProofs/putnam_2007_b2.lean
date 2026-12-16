import Mathlib

open Set Nat Function

/--
Suppose that $f: [0,1] \to \mathbb{R}$ has a continuous derivative and that $\int_0^1 f(x)\,dx = 0$. Prove that for every $\alpha \in (0,1)$,
\[
\left| \int_0^\alpha f(x)\,dx \right| \leq \frac{1}{8} \max_{0 \leq x
\leq 1} |f'(x)|.
\]
-/
lemma ibp_left (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (α : ℝ)
    (h0 : 0 < α) (h1 : α < 1) :
    ∫ x in (0)..α, f x = α * f α - ∫ x in (0)..α, x * deriv f x := by
  have hcont : ContinuousOn f (Icc 0 α) :=
    hf.continuousOn.mono (Icc_subset_Icc le_rfl h1.le)
  have hd : ∀ x ∈ Ioo 0 α, HasDerivAt f (deriv f x) x := by
    intro x hx
    have : DifferentiableAt ℝ f x :=
      (hf.differentiableOn (by norm_num)).differentiableAt
        (Icc_mem_nhds hx.1 (hx.2.trans h1))
    exact this.hasDerivAt
  have hc : ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc one_pos) le_rfl
  have hg : IntervalIntegrable (fun x => x * derivWithin f (Icc 0 1) x)
      MeasureTheory.volume 0 α := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h0.le]
    exact continuousOn_id.mul (hc.mono (Icc_subset_Icc le_rfl h1.le))
  have hint2 : IntervalIntegrable (fun x => x * deriv f x)
      MeasureTheory.volume 0 α := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le h0.le).2
    apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le h0.le).1 hg).congr_fun
      _ measurableSet_Ioo
    intro x hx
    simp only
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 (hx.2.trans h1))]
  have hfi : IntervalIntegrable f MeasureTheory.volume 0 α := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h0.le]
    exact hcont
  have key : ∫ x in (0)..α, (f x + x * deriv f x) = α * f α - 0 * f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0.le
      (f := fun x => x * f x) (continuousOn_id.mul hcont)
      (fun x hx => ((hasDerivAt_id' x).mul (hd x hx)).congr_deriv (by ring))
      (hfi.add hint2)
  rw [intervalIntegral.integral_add hfi hint2] at key
  linarith

lemma ibp_right (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (α : ℝ)
    (h0 : 0 < α) (h1 : α < 1) :
    ∫ x in α..1, f x = (1 - α) * f α - ∫ x in α..1, (x - 1) * deriv f x := by
  have hsub : uIcc α 1 ⊆ Icc (0:ℝ) 1 := by
    rw [uIcc_of_le h1.le]; exact Icc_subset_Icc h0.le le_rfl
  have hc : ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc one_pos) le_rfl
  have hint : IntervalIntegrable (deriv f) MeasureTheory.volume α 1 := by
    have h : IntervalIntegrable (derivWithin f (Icc 0 1)) MeasureTheory.volume α 1 :=
      (hc.mono hsub).intervalIntegrable
    have hEq : EqOn (derivWithin f (Icc 0 1)) (deriv f) (Ioo α 1) := fun x hx =>
      derivWithin_of_mem_nhds (Icc_mem_nhds (h0.trans hx.1) hx.2)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h1.le] at h ⊢
    exact h.congr_fun hEq measurableSet_Ioo
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := α) (b := 1) (u := fun x => x - 1) (u' := fun _ => (1:ℝ))
    (v := f) (v' := deriv f)
    (by fun_prop) (hf.continuousOn.mono hsub)
    (fun x _ => (hasDerivAt_id x).sub_const 1)
    (fun x hx => by
      rw [min_eq_left h1.le, max_eq_right h1.le] at hx
      have hmem : Icc (0:ℝ) 1 ∈ nhds x := Icc_mem_nhds (h0.trans hx.1) hx.2
      exact ((hf.differentiableOn (by norm_num) x
        ⟨(h0.trans hx.1).le, hx.2.le⟩).differentiableAt hmem).hasDerivAt)
    intervalIntegrable_const hint
  simp only [one_mul, sub_self, zero_mul] at key
  rw [key]
  ring

lemma split_integral (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (α : ℝ)
    (h0 : 0 < α) (h1 : α < 1) :
    ∫ x in (0)..1, f x = (∫ x in (0)..α, f x) + ∫ x in α..1, f x := by
  have hc : ContinuousOn f (Icc 0 1) := hf.continuousOn
  have hi1 : IntervalIntegrable f MeasureTheory.volume 0 α := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h0.le]
    exact hc.mono (Icc_subset_Icc le_rfl h1.le)
  have hi2 : IntervalIntegrable f MeasureTheory.volume α 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h1.le]
    exact hc.mono (Icc_subset_Icc h0.le le_rfl)
  exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm

lemma bound_left (g : ℝ → ℝ) (M α : ℝ) (hα : 0 ≤ α)
    (hg : ∀ x ∈ Icc (0 : ℝ) α, |g x| ≤ M) :
    |∫ x in (0)..α, x * g x| ≤ M * α ^ 2 / 2 := by
  have hb : ∀ x ∈ Ioc (0 : ℝ) α, ‖x * g x‖ ≤ M * x := by
    intro x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx.1, mul_comm M x]
    exact mul_le_mul_of_nonneg_left (hg x ⟨hx.1.le, hx.2⟩) hx.1.le
  have hint : IntervalIntegrable (fun x : ℝ => M * x) MeasureTheory.volume 0 α :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have h := intervalIntegral.norm_integral_le_of_norm_le hα
    (Filter.Eventually.of_forall hb) hint
  have e : ∫ x in (0 : ℝ)..α, M * x = M * α ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [e, Real.norm_eq_abs] at h
  exact h

lemma bound_right (g : ℝ → ℝ) (M α : ℝ) (hα : α ≤ 1)
    (hg : ∀ x ∈ Icc α (1 : ℝ), |g x| ≤ M) :
    |∫ x in α..1, (x - 1) * g x| ≤ M * (1 - α) ^ 2 / 2 := by
  have hint : IntervalIntegrable (fun x : ℝ => M * (1 - x)) MeasureTheory.volume α 1 :=
    (by fun_prop : Continuous (fun x : ℝ => M * (1 - x))).intervalIntegrable _ _
  have h1 : ‖∫ x in α..1, (x - 1) * g x‖ ≤ ∫ x in α..1, M * (1 - x) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hα ?_ hint
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    have hgx := hg x ⟨hx.1.le, hx.2⟩
    have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
    rw [Real.norm_eq_abs, abs_mul, abs_sub_comm, abs_of_nonneg hx1, mul_comm M]
    exact mul_le_mul_of_nonneg_left hgx hx1
  have h2 : ∫ x in α..1, M * (1 - x) = M * (1 - α) ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  rw [← Real.norm_eq_abs, ← h2]
  exact h1

theorem putnam_2007_b2
    (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hfint : ∫ x in (0)..1, f x = 0)
    (max : ℝ)
    (heqmax : ∃ x ∈ Icc (0 : ℝ) 1, |deriv f x| = max)
    (hmaxub : ∀ x ∈ Icc (0 : ℝ) 1, |deriv f x| ≤ max)
    : (∀ α ∈ (Ioo (0 : ℝ) 1), |∫ x in (0)..α, f x| ≤ (1 / 8) * max) := by
  intro α hα
  obtain ⟨hα0, hα1⟩ := hα
  have hM : 0 ≤ max := by
    obtain ⟨x, _, hx'⟩ := heqmax
    rw [← hx']
    exact abs_nonneg _
  have hsum := hfint
  rw [split_integral f hf α hα0 hα1] at hsum
  have hA := ibp_left f hf α hα0 hα1
  have hB := ibp_right f hf α hα0 hα1
  have hS : ∫ x in (0)..α, f x =
      -(1 - α) * (∫ x in (0)..α, x * deriv f x)
        + α * (∫ x in α..1, (x - 1) * deriv f x) := by
    linear_combination (1 - α) * hA + (-α) * hB + α * hsum
  have h1 := bound_left (deriv f) max α hα0.le
    (fun x hx => hmaxub x ⟨hx.1, hx.2.trans hα1.le⟩)
  have h2 := bound_right (deriv f) max α hα1.le
    (fun x hx => hmaxub x ⟨hα0.le.trans hx.1, hx.2⟩)
  rw [hS]
  calc |-(1 - α) * (∫ x in (0)..α, x * deriv f x)
          + α * (∫ x in α..1, (x - 1) * deriv f x)|
      ≤ |-(1 - α) * (∫ x in (0)..α, x * deriv f x)|
          + |α * (∫ x in α..1, (x - 1) * deriv f x)| := abs_add_le _ _
    _ = (1 - α) * |∫ x in (0)..α, x * deriv f x|
          + α * |∫ x in α..1, (x - 1) * deriv f x| := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < 1 - α),
          abs_of_pos hα0]
    _ ≤ (1 - α) * (max * α ^ 2 / 2) + α * (max * (1 - α) ^ 2 / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith))
          (mul_le_mul_of_nonneg_left h2 hα0.le)
    _ ≤ 1 / 8 * max := by
        nlinarith [mul_nonneg hM (sq_nonneg (α - 1 / 2))]

#print axioms putnam_2007_b2
