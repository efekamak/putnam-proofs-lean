import Mathlib

/--
Suppose that $A$, $B$, $C$, and $D$ are distinct points, no three of which lie on a line, in the Euclidean plane. Show that if the squares of the lengths of the line segments $AB$, $AC$, $AD$, $BC$, $BD$, and $CD$ are rational numbers, then the quotient $\frac{\text{area}(\triangle ABC)}{\text{area}(\triangle ABD)}$ is a rational number.
-/
lemma triangle_volume (A B C : EuclideanSpace â„ (Fin 2)) :
    MeasureTheory.volume (convexHull â„ {A, B, C}) =
      ENNReal.ofReal (|(B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)| / 2) := by
  set S : Set (EuclideanSpace â„ (Fin 2)) := {x | 0 â‰¤ x 0 âˆ§ 0 â‰¤ x 1 âˆ§ x 0 + x 1 â‰¤ 1} with hS
  set M : Matrix (Fin 2) (Fin 2) â„ := !![B 0 - A 0, C 0 - A 0; B 1 - A 1, C 1 - A 1] with hM
  set L := Matrix.toEuclideanLin M with hL
  have hf : âˆ€ x, A + L x = A + x 0 â€¢ (B - A) + x 1 â€¢ (C - A) := by
    intro x
    ext i
    fin_cases i <;> simp [hL, hM, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hSc : Convex â„ S := by
    rintro x âŸ¨h1, h2, h3âŸ© y âŸ¨h4, h5, h6âŸ© a b ha hb hab
    simp only [hS, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine âŸ¨by positivity, by positivity, ?_âŸ©
    nlinarith
  have himg : convexHull â„ {A, B, C} = (fun x => A + x) '' (L '' S) := by
    rw [Set.image_image]
    apply Set.Subset.antisymm
    Â· apply convexHull_min
      Â· rintro p (rfl | rfl | rfl)
        Â· exact âŸ¨0, by simp [hS], by simpâŸ©
        Â· refine âŸ¨EuclideanSpace.single 0 1, by simp [hS], ?_âŸ©
          simp only [hf]; simp
        Â· refine âŸ¨EuclideanSpace.single 1 1, by simp [hS], ?_âŸ©
          simp only [hf]; simp
      Â· have := (hSc.linear_image L).translate A
        rwa [Set.image_image] at this
    Â· rintro _ âŸ¨x, âŸ¨h1, h2, h3âŸ©, rflâŸ©
      have := (convex_convexHull â„ ({A, B, C} : Set (EuclideanSpace â„ (Fin 2)))).sum_mem
        (t := Finset.univ) (w := ![1 - x 0 - x 1, x 0, x 1]) (z := ![A, B, C])
        (by intro i _; fin_cases i <;> simp <;> linarith)
        (by simp [Fin.sum_univ_three] <;> ring)
        (by intro i _; fin_cases i <;> apply subset_convexHull <;> simp)
      simp only [hf]
      convert this using 1
      simp [Fin.sum_univ_three]
      module
  have hdet : LinearMap.det L = M.det := by
    rw [hL, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  have hvS : MeasureTheory.volume S = ENNReal.ofReal (1/2) := by
    let S' : Set (â„ Ã— â„) := {p | 0 â‰¤ p.1 âˆ§ 0 â‰¤ p.2 âˆ§ p.1 + p.2 â‰¤ 1}
    have hm : MeasurableSet S' := by
      apply IsClosed.measurableSet
      exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    have he := (MeasureTheory.volume_preserving_finTwoArrow â„).comp
      (PiLp.volume_preserving_ofLp (Fin 2))
    have : S = (â‡‘MeasurableEquiv.finTwoArrow âˆ˜ WithLp.ofLp) â»Â¹' S' := rfl
    rw [this, he.measure_preimage hm.nullMeasurableSet,
      MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply hm]
    have : âˆ€ x : â„, MeasureTheory.volume (Prod.mk x â»Â¹' S') =
        (Set.Icc (0:â„) 1).indicator (fun x => ENNReal.ofReal (1 - x)) x := by
      intro x
      by_cases hx : x âˆˆ Set.Icc (0:â„) 1
      Â· rw [Set.indicator_of_mem hx]
        have : Prod.mk x â»Â¹' S' = Set.Icc 0 (1 - x) := by
          ext y
          simp only [S', Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Icc]
          constructor
          Â· rintro âŸ¨_, h, h'âŸ©; exact âŸ¨h, by linarithâŸ©
          Â· rintro âŸ¨h, h'âŸ©; exact âŸ¨hx.1, h, by linarithâŸ©
        rw [this, Real.volume_Icc, sub_zero]
      Â· rw [Set.indicator_of_notMem hx]
        have : Prod.mk x â»Â¹' S' = âˆ… := by
          ext y
          simp only [S', Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rintro âŸ¨h1, h2, h3âŸ©
          exact hx âŸ¨h1, by linarithâŸ©
        rw [this, MeasureTheory.measure_empty]
    simp only [this]
    rw [MeasureTheory.lintegral_indicator measurableSet_Icc,
      â† MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
    Â· rw [MeasureTheory.integral_Icc_eq_integral_Ioc, â† intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
      simp
      try norm_num
      all_goals rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0:â„) < 2), ENNReal.ofReal_ofNat]
    Â· exact (continuous_const.sub continuous_id).integrableOn_Icc
    Â· filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with x hx
      simp only [Pi.zero_apply]
      linarith [hx.2]
  rw [himg, Set.image_add_left, MeasureTheory.measure_preimage_add,
    MeasureTheory.Measure.addHaar_image_linearMap, hdet, hvS, â† ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [hM, Matrix.det_fin_two_of, show (B 0 - A 0) * (C 1 - A 1) - (C 0 - A 0) * (B 1 - A 1)
    = (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) by ring]
  ring

lemma det_ne_zero_of_not_collinear (A B D : EuclideanSpace â„ (Fin 2))
    (h : Â¬Collinear â„ {A, B, D}) :
    (B 0 - A 0) * (D 1 - A 1) - (B 1 - A 1) * (D 0 - A 0) â‰  0 := by
  intro hdet
  apply h
  rw [collinear_iff_of_mem (Set.mem_insert A _)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  by_cases hBA : B = A
  Â· refine âŸ¨D - A, âŸ¨0, by simpâŸ©, âŸ¨0, by simp [hBA]âŸ©, âŸ¨1, by simpâŸ©âŸ©
  Â· have key : âˆƒ t : â„, D 0 - A 0 = t * (B 0 - A 0) âˆ§ D 1 - A 1 = t * (B 1 - A 1) := by
      by_cases h0 : B 0 - A 0 = 0
      Â· have h1 : B 1 - A 1 â‰  0 := by
          intro h1
          apply hBA
          ext i
          fin_cases i
          Â· simp only [Fin.zero_eta]; linarith
          Â· simp only [Fin.mk_one]; linarith
        have d0 : D 0 - A 0 = 0 := by
          have : (B 1 - A 1) * (D 0 - A 0) = 0 := by
            rw [h0] at hdet; linarith
          exact (mul_eq_zero.mp this).resolve_left h1
        exact âŸ¨(D 1 - A 1) / (B 1 - A 1), by rw [d0, h0, mul_zero],
          by rw [div_mul_cancelâ‚€ _ h1]âŸ©
      Â· refine âŸ¨(D 0 - A 0) / (B 0 - A 0), (div_mul_cancelâ‚€ _ h0).symm, ?_âŸ©
        rw [div_mul_eq_mul_div, eq_div_iff h0]
        linarith
    obtain âŸ¨t, ht0, ht1âŸ© := key
    refine âŸ¨B - A, âŸ¨0, by simpâŸ©, âŸ¨1, by simpâŸ©, âŸ¨t, ?_âŸ©âŸ©
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul] <;> linarith

lemma dist_sq_eq (P Q : EuclideanSpace â„ (Fin 2)) :
    dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
    Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma det_mul_det (a0 a1 b0 b1 c0 c1 d0 d1 dAB dAC dAD dBC dBD dCD : â„)
    (hAB : dAB = (a0 - b0) ^ 2 + (a1 - b1) ^ 2)
    (hAC : dAC = (a0 - c0) ^ 2 + (a1 - c1) ^ 2)
    (hAD : dAD = (a0 - d0) ^ 2 + (a1 - d1) ^ 2)
    (hBC : dBC = (b0 - c0) ^ 2 + (b1 - c1) ^ 2)
    (hBD : dBD = (b0 - d0) ^ 2 + (b1 - d1) ^ 2)
    (hCD : dCD = (c0 - d0) ^ 2 + (c1 - d1) ^ 2) :
    ((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)) *
      ((b0 - a0) * (d1 - a1) - (b1 - a1) * (d0 - a0)) =
    dAB * ((dAC + dAD - dCD) / 2) - ((dAB + dAC - dBC) / 2) * ((dAB + dAD - dBD) / 2) := by
  subst hAB hAC hAD hBC hBD hCD
  ring

lemma det_sq (a0 a1 b0 b1 d0 d1 dAB dAD dBD : â„)
    (hAB : dAB = (a0 - b0) ^ 2 + (a1 - b1) ^ 2)
    (hAD : dAD = (a0 - d0) ^ 2 + (a1 - d1) ^ 2)
    (hBD : dBD = (b0 - d0) ^ 2 + (b1 - d1) ^ 2) :
    ((b0 - a0) * (d1 - a1) - (b1 - a1) * (d0 - a0)) ^ 2 =
    dAB * dAD - ((dAB + dAD - dBD) / 2) ^ 2 := by
  subst hAB hAD hBD
  ring

lemma abs_div_abs_rational (x y : â„) (hy : y â‰  0) (r1 r2 : â„š)
    (h1 : x * y = r1) (h2 : y ^ 2 = r2) :
    âˆƒ q : â„š, |x| / |y| = q := by
  refine âŸ¨|r1 / r2|, ?_âŸ©
  have h : x / y = (r1 : â„) / (r2 : â„) := by
    rw [â† h1, â† h2, sq, mul_div_mul_right _ _ hy]
  rw [â† abs_div, h, Rat.cast_abs, Rat.cast_div]

theorem putnam_2018_a6
  (A B C D : EuclideanSpace â„ (Fin 2))
  (PPprops : (EuclideanSpace â„ (Fin 2)) â†’ (EuclideanSpace â„ (Fin 2)) â†’ Prop)
  (hPPprops : âˆ€ P1 P2, PPprops P1 P2 â†” P1 â‰  P2 âˆ§ (âˆƒ q : â„š, (dist P1 P2) ^ 2 = q))
  (ABCDnoline : Â¬Collinear â„ {A, B, C} âˆ§ Â¬Collinear â„ {A, B, D} âˆ§ Â¬Collinear â„ {A, C, D} âˆ§ Â¬Collinear â„ {B, C, D})
  (ABCDsqrrat : PPprops A B âˆ§ PPprops A C âˆ§ PPprops A D âˆ§ PPprops B C âˆ§ PPprops B D âˆ§ PPprops C D) :
  âˆƒ q : â„š, (MeasureTheory.volume (convexHull â„ {A, B, C}) / MeasureTheory.volume (convexHull â„ {A, B, D})).toReal = q := by
  obtain âŸ¨-, hABD, -, -âŸ© := ABCDnoline
  obtain âŸ¨hAB, hAC, hAD, hBC, hBD, hCDâŸ© := ABCDsqrrat
  rw [hPPprops] at hAB hAC hAD hBC hBD hCD
  obtain âŸ¨-, qAB, hqABâŸ© := hAB
  obtain âŸ¨-, qAC, hqACâŸ© := hAC
  obtain âŸ¨-, qAD, hqADâŸ© := hAD
  obtain âŸ¨-, qBC, hqBCâŸ© := hBC
  obtain âŸ¨-, qBD, hqBDâŸ© := hBD
  obtain âŸ¨-, qCD, hqCDâŸ© := hCD
  have eAB : (qAB : â„) = (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by rw [â† hqAB, dist_sq_eq]
  have eAC : (qAC : â„) = (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2 := by rw [â† hqAC, dist_sq_eq]
  have eAD : (qAD : â„) = (A 0 - D 0) ^ 2 + (A 1 - D 1) ^ 2 := by rw [â† hqAD, dist_sq_eq]
  have eBC : (qBC : â„) = (B 0 - C 0) ^ 2 + (B 1 - C 1) ^ 2 := by rw [â† hqBC, dist_sq_eq]
  have eBD : (qBD : â„) = (B 0 - D 0) ^ 2 + (B 1 - D 1) ^ 2 := by rw [â† hqBD, dist_sq_eq]
  have eCD : (qCD : â„) = (C 0 - D 0) ^ 2 + (C 1 - D 1) ^ 2 := by rw [â† hqCD, dist_sq_eq]
  have hy : (B 0 - A 0) * (D 1 - A 1) - (B 1 - A 1) * (D 0 - A 0) â‰  0 :=
    det_ne_zero_of_not_collinear A B D hABD
  have h1 := det_mul_det (A 0) (A 1) (B 0) (B 1) (C 0) (C 1) (D 0) (D 1)
    _ _ _ _ _ _ eAB eAC eAD eBC eBD eCD
  have h2 := det_sq (A 0) (A 1) (B 0) (B 1) (D 0) (D 1) _ _ _ eAB eAD eBD
  rw [triangle_volume, triangle_volume]
  set x := (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) with hx
  set y := (B 0 - A 0) * (D 1 - A 1) - (B 1 - A 1) * (D 0 - A 0) with hyd
  have hx0 : 0 â‰¤ |x| / 2 := by positivity
  have hy0 : 0 â‰¤ |y| / 2 := by positivity
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hx0, ENNReal.toReal_ofReal hy0]
  have hyabs : |y| â‰  0 := abs_ne_zero.mpr hy
  have hsimp : |x| / 2 / (|y| / 2) = |x| / |y| := by field_simp
  rw [hsimp]
  apply abs_div_abs_rational x y hy
    (qAB * ((qAC + qAD - qCD) / 2) - ((qAB + qAC - qBC) / 2) * ((qAB + qAD - qBD) / 2))
    (qAB * qAD - ((qAB + qAD - qBD) / 2) ^ 2)
  Â· rw [h1]; push_cast; ring
  Â· rw [h2]; push_cast; ring

#print axioms putnam_2018_a6
