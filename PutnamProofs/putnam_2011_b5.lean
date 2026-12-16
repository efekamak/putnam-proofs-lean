import Mathlib

open Topology Filter Matrix

/--
Let $a_1, a_2, \dots$ be real numbers. Suppose that there is a constant $A$ such that for all $n$,
\[
\int_{-\infty}^\infty \left( \sum_{i=1}^n \frac{1}{1 + (x-a_i)^2} \right)^2\,dx \leq An.
\]
Prove there is a constant $B>0$ such that for all $n$,
\[
\sum_{i,j=1}^n (1 + (a_i - a_j)^2) \geq Bn^3.
\]
-/
-- Cauchy kernels are integrable against each other.
lemma kernel_integrable (p q : â„) :
    MeasureTheory.Integrable
      (fun x : â„ => 1 / (1 + (x - p) ^ 2) * (1 / (1 + (x - q) ^ 2))) := by
  have hpos : âˆ€ r x : â„, 0 < 1 + (x - r) ^ 2 := fun r x => by positivity
  have h1 : MeasureTheory.Integrable (fun x : â„ => (1 + (x - p) ^ 2)â»Â¹) :=
    integrable_inv_one_add_sq.comp_sub_right p
  have hc : âˆ€ r : â„, Continuous (fun x : â„ => 1 / (1 + (x - r) ^ 2)) := by
    intro r
    have h : Continuous (fun x : â„ => 1 + (x - r) ^ 2) := by fun_prop
    exact continuous_const.div h (fun x => (hpos r x).ne')
  refine h1.mono' ?_ ?_
  Â· exact ((hc p).mul (hc q)).aestronglyMeasurable
  Â· refine Filter.Eventually.of_forall (fun x => ?_)
    have ha : 0 < 1 / (1 + (x - p) ^ 2) := one_div_pos.mpr (hpos p x)
    have hb0 : 0 < 1 / (1 + (x - q) ^ 2) := one_div_pos.mpr (hpos q x)
    have hn : 0 â‰¤ 1 / (1 + (x - p) ^ 2) * (1 / (1 + (x - q) ^ 2)) :=
      (mul_pos ha hb0).le
    show â€–1 / (1 + (x - p) ^ 2) * (1 / (1 + (x - q) ^ 2))â€– â‰¤ (1 + (x - p) ^ 2)â»Â¹
    rw [Real.norm_of_nonneg hn]
    have hb : 1 / (1 + (x - q) ^ 2) â‰¤ 1 := by
      rw [div_le_one (hpos q x)]
      nlinarith [sq_nonneg (x - q)]
    calc 1 / (1 + (x - p) ^ 2) * (1 / (1 + (x - q) ^ 2))
        â‰¤ 1 / (1 + (x - p) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hb ha.le
      _ = (1 + (x - p) ^ 2)â»Â¹ := by simp
lemma kernel_integral (p q : â„) :
    âˆ« x : â„, 1 / (1 + (x - p) ^ 2) * (1 / (1 + (x - q) ^ 2))
      = 2 * Real.pi / (4 + (p - q) ^ 2) := by
  have hArcTop : Tendsto Real.arctan atTop (ğ“ (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hArcBot : Tendsto Real.arctan atBot (ğ“ (-(Real.pi / 2))) :=
    Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
  have key : âˆ€ d : â„, âˆ« x : â„, 1 / (1 + x ^ 2) * (1 / (1 + (x - d) ^ 2))
      = 2 * Real.pi / (4 + d ^ 2) := by
    intro d
    have hint : MeasureTheory.Integrable
        (fun x : â„ => 1 / (1 + x ^ 2) * (1 / (1 + (x - d) ^ 2))) := by
      have h := kernel_integrable 0 d
      simp only [sub_zero] at h
      exact h
    have hs : âˆ€ x : â„, (1 + x ^ 2) â‰  0 := fun x => by positivity
    have hs2 : âˆ€ x : â„, HasDerivAt (fun x : â„ => 1 + x ^ 2) (2 * x) x := by
      intro x
      have h1 := hasDerivAt_id' x
      have h2 := (h1.mul h1).const_add 1
      have h3 : (fun x : â„ => 1 + x ^ 2) = fun x => 1 + x * x := by
        funext y; ring
      rw [h3]
      exact h2.congr_deriv (by ring)
    have hs3 : âˆ€ x : â„, HasDerivAt (fun x : â„ => 1 + (x - d) ^ 2) (2 * (x - d)) x := by
      intro x
      have h1 : HasDerivAt (fun x : â„ => x - d) 1 x := (hasDerivAt_id' x).sub_const d
      have h2 := (h1.mul h1).const_add 1
      have h3 : (fun x : â„ => 1 + (x - d) ^ 2) = fun x => 1 + (x - d) * (x - d) := by
        funext y; ring
      rw [h3]
      exact h2.congr_deriv (by ring)
    by_cases hd : d = 0
    Â· subst hd
      simp only [sub_zero] at hint âŠ¢
      have hF : âˆ€ x : â„, HasDerivAt
          (fun x : â„ => 1 / 2 * (x / (1 + x ^ 2)) + 1 / 2 * Real.arctan x)
          (1 / (1 + x ^ 2) * (1 / (1 + x ^ 2))) x := by
        intro x
        have h1 : HasDerivAt (fun x : â„ => x) 1 x := hasDerivAt_id' x
        have h2 := h1.div (hs2 x) (hs x)
        have h3 := (h2.const_mul (1 / 2)).add ((Real.hasDerivAt_arctan x).const_mul (1 / 2))
        refine h3.congr_deriv ?_
        have := hs x
        field_simp
        ring
      have hlim : âˆ€ l : Filter â„, Tendsto (fun x : â„ => xâ»Â¹) l (ğ“ 0) â†’
          (âˆ€á¶  x in l, x â‰  0) â†’
          Tendsto (fun x : â„ => x / (1 + x ^ 2)) l (ğ“ 0) := by
        intro l hl hne
        have h1 : Tendsto (fun x : â„ => xâ»Â¹ ^ 2 + 1) l (ğ“ (0 ^ 2 + 1)) :=
          (hl.pow 2).add_const 1
        have h2 := hl.div h1 (by norm_num)
        have h3 : Tendsto (fun x : â„ => xâ»Â¹ / (xâ»Â¹ ^ 2 + 1)) l (ğ“ 0) :=
          h2.mono_right (le_of_eq (by norm_num))
        refine h3.congr' ?_
        filter_upwards [hne] with x hx
        show xâ»Â¹ / (xâ»Â¹ ^ 2 + 1) = x / (1 + x ^ 2)
        have := hs x
        have hden : xâ»Â¹ ^ 2 + 1 â‰  0 := by positivity
        rw [div_eq_iff hden]
        field_simp
        try ring
      have hb := ((hlim atBot tendsto_inv_atBot_zero (Filter.eventually_ne_atBot 0)).const_mul
        (1 / 2)).add (hArcBot.const_mul (1 / 2))
      have ht := ((hlim atTop tendsto_inv_atTop_zero (Filter.eventually_ne_atTop 0)).const_mul
        (1 / 2)).add (hArcTop.const_mul (1 / 2))
      have := MeasureTheory.integral_of_hasDerivAt_of_tendsto hF hint hb ht
      refine this.trans ?_
      ring
    Â· have hd4 : (4 + d ^ 2) â‰  0 := by positivity
      have hF : âˆ€ x : â„, HasDerivAt
          (fun x : â„ => 1 / (d * (4 + d ^ 2)) * (Real.log (1 + x ^ 2) - Real.log (1 + (x - d) ^ 2))
            + 1 / (4 + d ^ 2) * (Real.arctan x + Real.arctan (x - d)))
          (1 / (1 + x ^ 2) * (1 / (1 + (x - d) ^ 2))) x := by
        intro x
        have hx1 := hs x
        have hx2 := hs (x - d)
        have hL1 := (hs2 x).log hx1
        have hL2 := (hs3 x).log hx2
        have hA1 := Real.hasDerivAt_arctan x
        have hA2 := ((hasDerivAt_id' x).sub_const d).arctan
        have h := ((hL1.sub hL2).const_mul (1 / (d * (4 + d ^ 2)))).add
          ((hA1.add hA2).const_mul (1 / (4 + d ^ 2)))
        refine h.congr_deriv ?_
        field_simp
        ring
      have hlog : âˆ€ l : Filter â„, Tendsto (fun x : â„ => xâ»Â¹) l (ğ“ 0) â†’
          (âˆ€á¶  x in l, x â‰  0) â†’
          Tendsto (fun x : â„ => Real.log (1 + x ^ 2) - Real.log (1 + (x - d) ^ 2)) l (ğ“ 0) := by
        intro l hl hne
        have hn : Tendsto (fun x : â„ => xâ»Â¹ ^ 2 + 1) l (ğ“ (0 ^ 2 + 1)) :=
          (hl.pow 2).add_const 1
        have hm : Tendsto (fun x : â„ => xâ»Â¹ ^ 2 + (1 - d * xâ»Â¹) ^ 2) l
            (ğ“ (0 ^ 2 + (1 - d * 0) ^ 2)) :=
          (hl.pow 2).add (((hl.const_mul d).const_sub 1).pow 2)
        have hq := hn.div hm (by norm_num)
        have hq1 : Tendsto (fun x : â„ => (xâ»Â¹ ^ 2 + 1) / (xâ»Â¹ ^ 2 + (1 - d * xâ»Â¹) ^ 2)) l (ğ“ 1) :=
          hq.mono_right (le_of_eq (by norm_num))
        have hlg := (Real.continuousAt_log one_ne_zero).tendsto.comp hq1
        rw [Real.log_one] at hlg
        refine hlg.congr' ?_
        filter_upwards [hne] with x hx
        show Real.log ((xâ»Â¹ ^ 2 + 1) / (xâ»Â¹ ^ 2 + (1 - d * xâ»Â¹) ^ 2))
          = Real.log (1 + x ^ 2) - Real.log (1 + (x - d) ^ 2)
        have h1 := hs x
        have h2 := hs (x - d)
        have hpos : 0 < xâ»Â¹ ^ 2 :=
          lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (inv_ne_zero hx)))
        have hpos2 : 0 < xâ»Â¹ ^ 2 + (1 - d * xâ»Â¹) ^ 2 := by
          linarith [sq_nonneg (1 - d * xâ»Â¹)]
        have hden := hpos2.ne'
        have e : (xâ»Â¹ ^ 2 + 1) / (xâ»Â¹ ^ 2 + (1 - d * xâ»Â¹) ^ 2)
            = (1 + x ^ 2) / (1 + (x - d) ^ 2) := by
          rw [div_eq_iff hden]
          field_simp
          try ring
        rw [e, Real.log_div h1 h2]
      have hT : Tendsto (fun x : â„ => x - d) atTop atTop :=
        Filter.tendsto_atTop_atTop.2 fun b => âŸ¨b + d, fun a ha => by show b â‰¤ a - d; linarithâŸ©
      have hB : Tendsto (fun x : â„ => x - d) atBot atBot :=
        Filter.tendsto_atBot_atBot.2 fun b => âŸ¨b + d, fun a ha => by show a - d â‰¤ b; linarithâŸ©
      have hAT : Tendsto (fun x : â„ => Real.arctan (x - d)) atTop (ğ“ (Real.pi / 2)) :=
        hArcTop.comp hT
      have hAB : Tendsto (fun x : â„ => Real.arctan (x - d)) atBot (ğ“ (-(Real.pi / 2))) :=
        hArcBot.comp hB
      have ht := ((hlog atTop tendsto_inv_atTop_zero
          (Filter.eventually_ne_atTop 0)).const_mul (1 / (d * (4 + d ^ 2)))).add
        ((hArcTop.add hAT).const_mul (1 / (4 + d ^ 2)))
      have hb := ((hlog atBot tendsto_inv_atBot_zero
          (Filter.eventually_ne_atBot 0)).const_mul (1 / (d * (4 + d ^ 2)))).add
        ((hArcBot.add hAB).const_mul (1 / (4 + d ^ 2)))
      have := MeasureTheory.integral_of_hasDerivAt_of_tendsto hF hint hb ht
      refine this.trans ?_
      ring
  have h := MeasureTheory.integral_sub_right_eq_self (Î¼ := MeasureTheory.volume)
    (fun y : â„ => 1 / (1 + y ^ 2) * (1 / (1 + (y - (q - p)) ^ 2))) p
  have e : âˆ€ x : â„, x - p - (q - p) = x - q := fun x => by ring
  simp only [e] at h
  rw [h, key (q - p), show (q - p) ^ 2 = (p - q) ^ 2 by ring]
lemma integral_sq_cauchy {Î¹ : Type*} [Fintype Î¹] (b : Î¹ â†’ â„) :
    âˆ« x : â„, (âˆ‘ i, 1 / (1 + (x - b i) ^ 2)) ^ 2
      = âˆ‘ i, âˆ‘ j, 2 * Real.pi / (4 + (b i - b j) ^ 2) := by
  have h : âˆ€ x : â„, (âˆ‘ i, 1 / (1 + (x - b i) ^ 2)) ^ 2
      = âˆ‘ i, âˆ‘ j, 1 / (1 + (x - b i) ^ 2) * (1 / (1 + (x - b j) ^ 2)) := by
    intro x
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
  have h' : (fun x : â„ => (âˆ‘ i, 1 / (1 + (x - b i) ^ 2)) ^ 2)
      = fun x => âˆ‘ i, âˆ‘ j, 1 / (1 + (x - b i) ^ 2) * (1 / (1 + (x - b j) ^ 2)) :=
    funext h
  rw [h']
  have hint : âˆ€ i, MeasureTheory.Integrable
      (fun x : â„ => âˆ‘ j, 1 / (1 + (x - b i) ^ 2) * (1 / (1 + (x - b j) ^ 2))) := by
    intro i
    first
      | exact MeasureTheory.integrable_finset_sum _
          (fun j _ => kernel_integrable (b i) (b j))
      | exact MeasureTheory.integrable_finsetSum _
          (fun j _ => kernel_integrable (b i) (b j))
  first
    | rw [MeasureTheory.integral_finset_sum _ (fun i _ => hint i)]
    | rw [MeasureTheory.integral_finsetSum _ (fun i _ => hint i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  first
    | rw [MeasureTheory.integral_finset_sum _ (fun j _ => kernel_integrable (b i) (b j))]
    | rw [MeasureTheory.integral_finsetSum _ (fun j _ => kernel_integrable (b i) (b j))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact kernel_integral (b i) (b j)
lemma pointwise_bound (d : â„) :
    1 / (1 + d ^ 2) â‰¤ (2 / Real.pi) * (2 * Real.pi / (4 + d ^ 2)) := by
  have hpi : Real.pi â‰  0 := Real.pi_ne_zero
  have h4 : (4 + d ^ 2) â‰  0 := by positivity
  have h : (2 / Real.pi) * (2 * Real.pi / (4 + d ^ 2)) = 4 / (4 + d ^ 2) := by
    field_simp <;> ring
  rw [h, div_le_div_iffâ‚€ (by positivity) (by positivity)]
  nlinarith [sq_nonneg d]
lemma cauchy_schwarz_pairs {Î¹ : Type*} [Fintype Î¹] (b : Î¹ â†’ â„) :
    ((Fintype.card Î¹ : â„•) : â„) ^ 4 â‰¤
      (âˆ‘ i, âˆ‘ j, 1 / (1 + (b i - b j) ^ 2)) * (âˆ‘ i, âˆ‘ j, (1 + (b i - b j) ^ 2)) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Î¹ Ã— Î¹))
    (fun p => Real.sqrt (1 / (1 + (b p.1 - b p.2) ^ 2)))
    (fun p => Real.sqrt (1 + (b p.1 - b p.2) ^ 2))
  have h1 : âˆ€ p : Î¹ Ã— Î¹, Real.sqrt (1 / (1 + (b p.1 - b p.2) ^ 2)) *
      Real.sqrt (1 + (b p.1 - b p.2) ^ 2) = 1 := by
    intro p
    rw [â† Real.sqrt_mul (by positivity), one_div, inv_mul_cancelâ‚€ (by positivity)]
    simp
  have h2 : âˆ€ p : Î¹ Ã— Î¹, (Real.sqrt (1 / (1 + (b p.1 - b p.2) ^ 2))) ^ 2
      = 1 / (1 + (b p.1 - b p.2) ^ 2) := fun p => Real.sq_sqrt (by positivity)
  have h3 : âˆ€ p : Î¹ Ã— Î¹, (Real.sqrt (1 + (b p.1 - b p.2) ^ 2)) ^ 2
      = 1 + (b p.1 - b p.2) ^ 2 := fun p => Real.sq_sqrt (by positivity)
  simp only [h1, h2, h3] at h
  have e : ((Fintype.card Î¹ : â„•) : â„) ^ 4 = (âˆ‘ p : Î¹ Ã— Î¹, (1 : â„)) ^ 2 := by
    simp <;> ring
  rw [e]
  refine h.trans_eq ?_
  simp only [Fintype.sum_prod_type]

theorem putnam_2011_b5
  (a : â„• â†’ â„)
  (h : âˆƒ A : â„, âˆ€ n : â„•, âˆ« x : â„, ((âˆ‘ i : Finset.range n, 1 / (1 + (x - a i) ^ 2)) ^ 2) â‰¤ A * n) :
  âˆƒ B : â„, B > 0 âˆ§
    âˆ€ n : â„•, âˆ‘' i : Finset.range n, âˆ‘' j : Finset.range n, (1 + (a i - a j) ^ 2) â‰¥ B * n ^ 3 := by
  obtain âŸ¨A, hAâŸ© := h
  set C : â„ := max (2 * A / Real.pi) 1 with hC
  have hCpos : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine âŸ¨1 / C, by positivity, fun n => ?_âŸ©
  simp only [tsum_fintype]
  have hn : (âˆ‘ i : Finset.range n, âˆ‘ j : Finset.range n,
      2 * Real.pi / (4 + (a i - a j) ^ 2)) â‰¤ A * n :=
    (integral_sq_cauchy (fun i : Finset.range n => a i)).symm.trans_le (hA n)
  have hS : (âˆ‘ i : Finset.range n, âˆ‘ j : Finset.range n, 1 / (1 + (a i - a j) ^ 2))
      â‰¤ C * n := by
    calc _ â‰¤ âˆ‘ i : Finset.range n, âˆ‘ j : Finset.range n,
            (2 / Real.pi) * (2 * Real.pi / (4 + (a i - a j) ^ 2)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pointwise_bound _
      _ = (2 / Real.pi) * âˆ‘ i : Finset.range n, âˆ‘ j : Finset.range n,
            2 * Real.pi / (4 + (a i - a j) ^ 2) := by
          simp only [Finset.mul_sum]
      _ â‰¤ (2 / Real.pi) * (A * n) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
      _ = (2 * A / Real.pi) * n := by ring
      _ â‰¤ C * n := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n)
  set S := (âˆ‘ i : Finset.range n, âˆ‘ j : Finset.range n, 1 / (1 + (a i - a j) ^ 2)) with hSdef
  set T := (âˆ‘ i : Finset.range n, âˆ‘ j : Finset.range n, (1 + (a i - a j) ^ 2)) with hTdef
  have hcs : (n : â„) ^ 4 â‰¤ S * T := by
    have := cauchy_schwarz_pairs (fun i : Finset.range n => a i)
    rw [Fintype.card_coe, Finset.card_range] at this
    exact this
  have hT : 0 â‰¤ T := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  have h1 : (n : â„) ^ 4 â‰¤ C * n * T := le_trans hcs (mul_le_mul_of_nonneg_right hS hT)
  have h2 : (n : â„) ^ 3 â‰¤ C * T := by
    by_cases hn0 : (n : â„) = 0
    Â· rw [hn0]
      nlinarith [mul_nonneg hCpos.le hT]
    Â· have hpos : (0 : â„) < n := lt_of_le_of_ne (Nat.cast_nonneg n) (Ne.symm hn0)
      exact le_of_mul_le_mul_left (by nlinarith [h1]) hpos
  rw [ge_iff_le]
  calc 1 / C * (n : â„) ^ 3 â‰¤ 1 / C * (C * T) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = T := by rw [â† mul_assoc, one_div_mul_cancel hCpos.ne', one_mul]

#print axioms putnam_2011_b5
