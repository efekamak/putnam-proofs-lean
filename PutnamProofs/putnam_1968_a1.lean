import Mathlib

/--
Prove that $$\frac{22}{7} - \pi = \int_{0}^{1} \frac{x^4(1 - x)^4}{1 + x^2} dx$$.
-/
lemma pointwise_decomp (x : â„) :
    x^4 * (1 - x)^4 / (1 + x^2)
      = (x^6 - 4*x^5 + 5*x^4 - 4*x^2 + 4) - 4 / (1 + x^2) := by
  have h : (1 + x^2) â‰  0 := by positivity
  rw [eq_sub_iff_add_eq, â† add_div, div_eq_iff h]
  ring

lemma poly_integral :
    âˆ« x in (0:â„)..1, (x^6 - 4*x^5 + 5*x^4 - 4*x^2 + 4) = 22/7 := by
  have h6 : IntervalIntegrable (fun x : â„ => x^6) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun x : â„ => x^6).intervalIntegrable _ _
  have h5 : IntervalIntegrable (fun x : â„ => 4*x^5) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun x : â„ => 4*x^5).intervalIntegrable _ _
  have h4 : IntervalIntegrable (fun x : â„ => 5*x^4) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun x : â„ => 5*x^4).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : â„ => 4*x^2) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun x : â„ => 4*x^2).intervalIntegrable _ _
  have h0 : IntervalIntegrable (fun _ : â„ => (4:â„)) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_add (((h6.sub h5).add h4).sub h2) h0,
    intervalIntegral.integral_sub ((h6.sub h5).add h4) h2,
    intervalIntegral.integral_add (h6.sub h5) h4,
    intervalIntegral.integral_sub h6 h5]
  simp only [intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_const, smul_eq_mul]
  norm_num

lemma arctan_integral :
    âˆ« x in (0:â„)..1, 4 / (1 + x^2) = Real.pi := by
  have h : (fun x : â„ => 4 / (1 + x^2)) = fun x : â„ => 4 * (1 / (1 + x^2)) := by
    funext x
    ring
  rw [h, intervalIntegral.integral_const_mul, integral_one_div_one_add_sq,
    Real.arctan_one, Real.arctan_zero]
  ring

lemma poly_intervalIntegrable :
    IntervalIntegrable (fun x : â„ => x^6 - 4*x^5 + 5*x^4 - 4*x^2 + 4)
      MeasureTheory.volume 0 1 := by
  apply Continuous.intervalIntegrable
  fun_prop

lemma rational_intervalIntegrable :
    IntervalIntegrable (fun x : â„ => 4 / (1 + x^2)) MeasureTheory.volume 0 1 := by
  apply Continuous.intervalIntegrable
  have h : âˆ€ x : â„, (1 : â„) + x^2 â‰  0 := fun x => by positivity
  have hc : Continuous (fun x : â„ => (1 : â„) + x^2) := by continuity
  exact Continuous.div continuous_const hc h

theorem putnam_1968_a1
    : 22/7 - Real.pi = âˆ« x in (0)..1, x^4 * (1 - x)^4 / (1 + x^2) := by
  rw [intervalIntegral.integral_congr
    (g := fun x : â„ => (x^6 - 4*x^5 + 5*x^4 - 4*x^2 + 4) - 4 / (1 + x^2))
    (fun x _ => pointwise_decomp x)]
  rw [intervalIntegral.integral_sub poly_intervalIntegrable rational_intervalIntegrable,
    poly_integral, arctan_integral]

#print axioms putnam_1968_a1
