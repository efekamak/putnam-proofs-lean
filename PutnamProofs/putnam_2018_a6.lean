import Mathlib

/--
Suppose that $A$, $B$, $C$, and $D$ are distinct points, no three of which lie on a line, in the Euclidean plane. Show that if the squares of the lengths of the line segments $AB$, $AC$, $AD$, $BC$, $BD$, and $CD$ are rational numbers, then the quotient $\frac{\text{area}(\triangle ABC)}{\text{area}(\triangle ABD)}$ is a rational number.
-/
lemma triangle_volume (A B C : EuclideanSpace ℝ (Fin 2)) :
    MeasureTheory.volume (convexHull ℝ {A, B, C}) =
      ENNReal.ofReal (|(B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)| / 2) := by
  set S : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1} with hS
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![B 0 - A 0, C 0 - A 0; B 1 - A 1, C 1 - A 1] with hM
  set L := Matrix.toEuclideanLin M with hL
  have hf : ∀ x, A + L x = A + x 0 • (B - A) + x 1 • (C - A) := by
    intro x
    ext i
    fin_cases i <;> simp [hL, hM, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hSc : Convex ℝ S := by
    rintro x ⟨h1, h2, h3⟩ y ⟨h4, h5, h6⟩ a b ha hb hab
    simp only [hS, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨by positivity, by positivity, ?_⟩
    nlinarith
  have himg : convexHull ℝ {A, B, C} = (fun x => A + x) '' (L '' S) := by
    rw [Set.image_image]
    apply Set.Subset.antisymm
    · apply convexHull_min
      · rintro p (rfl | rfl | rfl)
        · exact ⟨0, by simp [hS], by simp⟩
        · refine ⟨EuclideanSpace.single 0 1, by simp [hS], ?_⟩
          simp only [hf]; simp
        · refine ⟨EuclideanSpace.single 1 1, by simp [hS], ?_⟩
          simp only [hf]; simp
      · have := (hSc.linear_image L).translate A
        rwa [Set.image_image] at this
    · rintro _ ⟨x, ⟨h1, h2, h3⟩, rfl⟩
      have := (convex_convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))).sum_mem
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
    let S' : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
    have hm : MeasurableSet S' := by
      apply IsClosed.measurableSet
      exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    have he := (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (PiLp.volume_preserving_ofLp (Fin 2))
    have : S = (⇑MeasurableEquiv.finTwoArrow ∘ WithLp.ofLp) ⁻¹' S' := rfl
    rw [this, he.measure_preimage hm.nullMeasurableSet,
      MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply hm]
    have : ∀ x : ℝ, MeasureTheory.volume (Prod.mk x ⁻¹' S') =
        (Set.Icc (0:ℝ) 1).indicator (fun x => ENNReal.ofReal (1 - x)) x := by
      intro x
      by_cases hx : x ∈ Set.Icc (0:ℝ) 1
      · rw [Set.indicator_of_mem hx]
        have : Prod.mk x ⁻¹' S' = Set.Icc 0 (1 - x) := by
          ext y
          simp only [S', Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Icc]
          constructor
          · rintro ⟨_, h, h'⟩; exact ⟨h, by linarith⟩
          · rintro ⟨h, h'⟩; exact ⟨hx.1, h, by linarith⟩
        rw [this, Real.volume_Icc, sub_zero]
      · rw [Set.indicator_of_notMem hx]
        have : Prod.mk x ⁻¹' S' = ∅ := by
          ext y
          simp only [S', Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, h3⟩
          exact hx ⟨h1, by linarith⟩
        rw [this, MeasureTheory.measure_empty]
    simp only [this]
    rw [MeasureTheory.lintegral_indicator measurableSet_Icc,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
    · rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
      simp
      try norm_num
      all_goals rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_ofNat]
    · exact (continuous_const.sub continuous_id).integrableOn_Icc
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with x hx
      simp only [Pi.zero_apply]
      linarith [hx.2]
  rw [himg, Set.image_add_left, MeasureTheory.measure_preimage_add,
    MeasureTheory.Measure.addHaar_image_linearMap, hdet, hvS, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [hM, Matrix.det_fin_two_of, show (B 0 - A 0) * (C 1 - A 1) - (C 0 - A 0) * (B 1 - A 1)
    = (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) by ring]
  ring

lemma det_ne_zero_of_not_collinear (A B D : EuclideanSpace ℝ (Fin 2))
    (h : ¬Collinear ℝ {A, B, D}) :
    (B 0 - A 0) * (D 1 - A 1) - (B 1 - A 1) * (D 0 - A 0) ≠ 0 := by
  intro hdet
  apply h
  rw [collinear_iff_of_mem (Set.mem_insert A _)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  by_cases hBA : B = A
  · refine ⟨D - A, ⟨0, by simp⟩, ⟨0, by simp [hBA]⟩, ⟨1, by simp⟩⟩
  · have key : ∃ t : ℝ, D 0 - A 0 = t * (B 0 - A 0) ∧ D 1 - A 1 = t * (B 1 - A 1) := by
      by_cases h0 : B 0 - A 0 = 0
      · have h1 : B 1 - A 1 ≠ 0 := by
          intro h1
          apply hBA
          ext i
          fin_cases i
          · simp only [Fin.zero_eta]; linarith
          · simp only [Fin.mk_one]; linarith
        have d0 : D 0 - A 0 = 0 := by
          have : (B 1 - A 1) * (D 0 - A 0) = 0 := by
            rw [h0] at hdet; linarith
          exact (mul_eq_zero.mp this).resolve_left h1
        exact ⟨(D 1 - A 1) / (B 1 - A 1), by rw [d0, h0, mul_zero],
          by rw [div_mul_cancel₀ _ h1]⟩
      · refine ⟨(D 0 - A 0) / (B 0 - A 0), (div_mul_cancel₀ _ h0).symm, ?_⟩
        rw [div_mul_eq_mul_div, eq_div_iff h0]
        linarith
    obtain ⟨t, ht0, ht1⟩ := key
    refine ⟨B - A, ⟨0, by simp⟩, ⟨1, by simp⟩, ⟨t, ?_⟩⟩
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul] <;> linarith

lemma dist_sq_eq (P Q : EuclideanSpace ℝ (Fin 2)) :
    dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
    Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma det_mul_det (a0 a1 b0 b1 c0 c1 d0 d1 dAB dAC dAD dBC dBD dCD : ℝ)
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

lemma det_sq (a0 a1 b0 b1 d0 d1 dAB dAD dBD : ℝ)
    (hAB : dAB = (a0 - b0) ^ 2 + (a1 - b1) ^ 2)
    (hAD : dAD = (a0 - d0) ^ 2 + (a1 - d1) ^ 2)
    (hBD : dBD = (b0 - d0) ^ 2 + (b1 - d1) ^ 2) :
    ((b0 - a0) * (d1 - a1) - (b1 - a1) * (d0 - a0)) ^ 2 =
    dAB * dAD - ((dAB + dAD - dBD) / 2) ^ 2 := by
  subst hAB hAD hBD
  ring

lemma abs_div_abs_rational (x y : ℝ) (hy : y ≠ 0) (r1 r2 : ℚ)
    (h1 : x * y = r1) (h2 : y ^ 2 = r2) :
    ∃ q : ℚ, |x| / |y| = q := by
  refine ⟨|r1 / r2|, ?_⟩
  have h : x / y = (r1 : ℝ) / (r2 : ℝ) := by
    rw [← h1, ← h2, sq, mul_div_mul_right _ _ hy]
  rw [← abs_div, h, Rat.cast_abs, Rat.cast_div]

theorem putnam_2018_a6
  (A B C D : EuclideanSpace ℝ (Fin 2))
  (PPprops : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → Prop)
  (hPPprops : ∀ P1 P2, PPprops P1 P2 ↔ P1 ≠ P2 ∧ (∃ q : ℚ, (dist P1 P2) ^ 2 = q))
  (ABCDnoline : ¬Collinear ℝ {A, B, C} ∧ ¬Collinear ℝ {A, B, D} ∧ ¬Collinear ℝ {A, C, D} ∧ ¬Collinear ℝ {B, C, D})
  (ABCDsqrrat : PPprops A B ∧ PPprops A C ∧ PPprops A D ∧ PPprops B C ∧ PPprops B D ∧ PPprops C D) :
  ∃ q : ℚ, (MeasureTheory.volume (convexHull ℝ {A, B, C}) / MeasureTheory.volume (convexHull ℝ {A, B, D})).toReal = q := by
  obtain ⟨-, hABD, -, -⟩ := ABCDnoline
  obtain ⟨hAB, hAC, hAD, hBC, hBD, hCD⟩ := ABCDsqrrat
  rw [hPPprops] at hAB hAC hAD hBC hBD hCD
  obtain ⟨-, qAB, hqAB⟩ := hAB
  obtain ⟨-, qAC, hqAC⟩ := hAC
  obtain ⟨-, qAD, hqAD⟩ := hAD
  obtain ⟨-, qBC, hqBC⟩ := hBC
  obtain ⟨-, qBD, hqBD⟩ := hBD
  obtain ⟨-, qCD, hqCD⟩ := hCD
  have eAB : (qAB : ℝ) = (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by rw [← hqAB, dist_sq_eq]
  have eAC : (qAC : ℝ) = (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2 := by rw [← hqAC, dist_sq_eq]
  have eAD : (qAD : ℝ) = (A 0 - D 0) ^ 2 + (A 1 - D 1) ^ 2 := by rw [← hqAD, dist_sq_eq]
  have eBC : (qBC : ℝ) = (B 0 - C 0) ^ 2 + (B 1 - C 1) ^ 2 := by rw [← hqBC, dist_sq_eq]
  have eBD : (qBD : ℝ) = (B 0 - D 0) ^ 2 + (B 1 - D 1) ^ 2 := by rw [← hqBD, dist_sq_eq]
  have eCD : (qCD : ℝ) = (C 0 - D 0) ^ 2 + (C 1 - D 1) ^ 2 := by rw [← hqCD, dist_sq_eq]
  have hy : (B 0 - A 0) * (D 1 - A 1) - (B 1 - A 1) * (D 0 - A 0) ≠ 0 :=
    det_ne_zero_of_not_collinear A B D hABD
  have h1 := det_mul_det (A 0) (A 1) (B 0) (B 1) (C 0) (C 1) (D 0) (D 1)
    _ _ _ _ _ _ eAB eAC eAD eBC eBD eCD
  have h2 := det_sq (A 0) (A 1) (B 0) (B 1) (D 0) (D 1) _ _ _ eAB eAD eBD
  rw [triangle_volume, triangle_volume]
  set x := (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) with hx
  set y := (B 0 - A 0) * (D 1 - A 1) - (B 1 - A 1) * (D 0 - A 0) with hyd
  have hx0 : 0 ≤ |x| / 2 := by positivity
  have hy0 : 0 ≤ |y| / 2 := by positivity
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hx0, ENNReal.toReal_ofReal hy0]
  have hyabs : |y| ≠ 0 := abs_ne_zero.mpr hy
  have hsimp : |x| / 2 / (|y| / 2) = |x| / |y| := by field_simp
  rw [hsimp]
  apply abs_div_abs_rational x y hy
    (qAB * ((qAC + qAD - qCD) / 2) - ((qAB + qAC - qBC) / 2) * ((qAB + qAD - qBD) / 2))
    (qAB * qAD - ((qAB + qAD - qBD) / 2) ^ 2)
  · rw [h1]; push_cast; ring
  · rw [h2]; push_cast; ring

#print axioms putnam_2018_a6
