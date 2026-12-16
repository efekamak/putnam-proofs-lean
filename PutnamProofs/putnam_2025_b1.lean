import Mathlib

open Affine EuclideanGeometry

/--
Suppose that each point in the plane is colored either red or green, subject to the following
condition: For every three noncollinear points $A$, $B$, $C$ of the same color, the center of the
circle passing through $A$, $B$, $C$ is also this color. Prove that all points of the plane are the
same color.
-/
lemma color_center_of_three
    (color : EuclideanSpace â„ (Fin 2) â†’ Bool)
    (h : âˆ€ (s : Simplex â„ (EuclideanSpace â„ (Fin 2)) 2),
      (âˆ€ i j : Fin 3, color (s.points i) = color (s.points j)) â†’
      color s.circumcenter = color (s.points 0))
    (O A B C : EuclideanSpace â„ (Fin 2))
    (hAB : A â‰  B) (hAC : A â‰  C) (hBC : B â‰  C)
    (hB : dist B O = dist A O) (hC : dist C O = dist A O)
    (cB : color B = color A) (cC : color C = color A) :
    color O = color A := by
  have hcos : Cospherical ({A, B, C} : Set (EuclideanSpace â„ (Fin 2))) := by
    refine âŸ¨O, dist A O, ?_âŸ©
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with h1 | h1 | h1
    Â· rw [h1]
    Â· rw [h1]; exact hB
    Â· rw [h1]; exact hC
  have hind := hcos.affineIndependent_of_ne hAB hAC hBC
  let s : Simplex â„ (EuclideanSpace â„ (Fin 2)) 2 := âŸ¨![A, B, C], hindâŸ©
  have hspan : affineSpan â„ (Set.range s.points) = âŠ¤ := by
    have : AffineIndependent â„ s.points := s.independent
    rw [this.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp
  have hO : O = s.circumcenter :=
    s.eq_circumcenter_of_dist_eq (by rw [hspan]; simp) (r := dist A O)
      (by intro i; fin_cases i <;> simp [s, hB, hC])
  have hcol : âˆ€ i j : Fin 3, color (s.points i) = color (s.points j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [s, cB, cC]
  have := h s hcol
  rw [hO]
  exact this

lemma bad_finite
    (color : EuclideanSpace â„ (Fin 2) â†’ Bool)
    (h : âˆ€ (s : Simplex â„ (EuclideanSpace â„ (Fin 2)) 2),
      (âˆ€ i j : Fin 3, color (s.points i) = color (s.points j)) â†’
      color s.circumcenter = color (s.points 0))
    (O : EuclideanSpace â„ (Fin 2)) (t : â„) :
    {P : EuclideanSpace â„ (Fin 2) | dist P O = t âˆ§ color P â‰  color O}.Finite := by
  by_contra hinf
  obtain âŸ¨u, hu, hcardâŸ© := Set.Infinite.exists_subset_card_eq hinf 3
  obtain âŸ¨A, B, C, hAB, hAC, hBC, rflâŸ© := Finset.card_eq_three.mp hcard
  have hA : A âˆˆ {P : EuclideanSpace â„ (Fin 2) | dist P O = t âˆ§ color P â‰  color O} :=
    hu (by simp)
  have hB : B âˆˆ {P : EuclideanSpace â„ (Fin 2) | dist P O = t âˆ§ color P â‰  color O} :=
    hu (by simp)
  have hC : C âˆˆ {P : EuclideanSpace â„ (Fin 2) | dist P O = t âˆ§ color P â‰  color O} :=
    hu (by simp)
  simp only [Set.mem_setOf_eq] at hA hB hC
  have e1 := hA.2
  have e2 := hB.2
  have e3 := hC.2
  have cB : color B = color A := by
    revert e1 e2
    cases color A <;> cases color B <;> cases color O <;> simp
  have cC : color C = color A := by
    revert e1 e3
    cases color A <;> cases color C <;> cases color O <;> simp
  have := color_center_of_three color h O A B C hAB hAC hBC
    (by rw [hB.1, hA.1]) (by rw [hC.1, hA.1]) cB cC
  exact hA.2 this.symm

lemma exists_dist_dist (O G : EuclideanSpace â„ (Fin 2)) (t s : â„)
    (ht : 0 â‰¤ t) (hs : 0 â‰¤ s)
    (h1 : |t - dist O G| â‰¤ s) (h2 : s â‰¤ t + dist O G) :
    âˆƒ P : EuclideanSpace â„ (Fin 2), dist P O = t âˆ§ dist P G = s := by
  have hsq : âˆ€ (P Q : EuclideanSpace â„ (Fin 2)) (r : â„), 0 â‰¤ r â†’
      (P 0 - Q 0)^2 + (P 1 - Q 1)^2 = r^2 â†’ dist P Q = r := by
    intro P Q r hr h
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, h]
    exact Real.sqrt_sq hr
  have hd2 : (dist O G)^2 = (G 0 - O 0)^2 + (G 1 - O 1)^2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
      Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]; ring
  have hOG : dist O G = 0 â†’ O = G := dist_eq_zero.mp
  have hd0 : 0 â‰¤ dist O G := dist_nonneg
  generalize dist O G = d at hd2 h1 h2 hOG hd0
  rcases eq_or_lt_of_le hd0 with h0 | hpos
  Â· have hOG' := hOG h0.symm
    have hst : s = t := by
      rw [â† h0] at h1 h2
      have : |t - 0| = t := by rw [sub_zero]; exact abs_of_nonneg ht
      linarith
    rw [â† hOG']
    have hP : dist (!â‚‚[O 0 + t, O 1] : EuclideanSpace â„ (Fin 2)) O = t := by
      apply hsq _ _ _ ht
      simp <;> ring
    exact âŸ¨_, hP, by rw [hst]; exact hPâŸ©
  Â· have hs2a : (t - d)^2 â‰¤ s^2 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
    have hs2b : s^2 â‰¤ (t + d)^2 := pow_le_pow_leftâ‚€ hs h2 2
    have hX1 : t^2 + d^2 - s^2 â‰¤ 2*t*d := by nlinarith
    have hX2 : -(2*t*d) â‰¤ t^2 + d^2 - s^2 := by nlinarith
    have hprod := mul_nonneg (sub_nonneg.2 hX1) (sub_nonneg.2 hX2)
    obtain âŸ¨c, hcâŸ© : âˆƒ c : â„, c * d^2 = (t^2 + d^2 - s^2)/2 :=
      âŸ¨(t^2 + d^2 - s^2)/(2*d^2), by field_simpâŸ©
    have hmul : 0 â‰¤ (t^2 - c^2*d^2) * d^2 := by
      have : (t^2 - c^2*d^2) * d^2 = t^2*d^2 - (c*d^2)^2 := by ring
      rw [this, hc]
      nlinarith [hprod]
    have hnn : 0 â‰¤ t^2 - c^2*d^2 := by
      by_contra hneg
      push_neg at hneg
      have := mul_neg_of_neg_of_pos hneg (pow_pos hpos 2)
      linarith
    obtain âŸ¨e, heâŸ© : âˆƒ e : â„, e^2 * d^2 = t^2 - c^2*d^2 :=
      âŸ¨Real.sqrt (t^2 - c^2*d^2) / d, by
        rw [div_pow, Real.sq_sqrt hnn]; field_simpâŸ©
    refine âŸ¨!â‚‚[O 0 + c*(G 0 - O 0) - e*(G 1 - O 1),
      O 1 + c*(G 1 - O 1) + e*(G 0 - O 0)], ?_, ?_âŸ©
    Â· apply hsq _ _ _ ht
      simp
      linear_combination (-(c^2+e^2)) * hd2 + he
    Â· apply hsq _ _ _ hs
      simp
      linear_combination (-((c-1)^2+e^2)) * hd2 + he - 2 * hc

lemma exists_Ioo_not_mem (a b : â„) (hab : a < b) (S : Set â„) (hS : S.Finite) :
    âˆƒ s, a < s âˆ§ s < b âˆ§ s âˆ‰ S := by
  have h : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
  obtain âŸ¨s, hs, hnsâŸ© := (h.diff hS).nonempty
  exact âŸ¨s, hs.1, hs.2, hnsâŸ©

theorem putnam_2025_b1
    (color : EuclideanSpace â„ (Fin 2) â†’ Bool)
    (h : âˆ€ (s : Simplex â„ (EuclideanSpace â„ (Fin 2)) 2),
      (âˆ€ i j : Fin 3, color (s.points i) = color (s.points j)) â†’
      color s.circumcenter = color (s.points 0)) :
    âˆƒ c : Bool, âˆ€ P : EuclideanSpace â„ (Fin 2), color P = c := by
  have key : âˆ€ O G : EuclideanSpace â„ (Fin 2), color G = color O := by
    intro O G
    by_cases hGO : G = O
    Â· rw [hGO]
    have hdpos : 0 < dist O G := dist_pos.mpr (Ne.symm hGO)
    set d := dist O G with hd
    set B := {P : EuclideanSpace â„ (Fin 2) | dist P O = d / 2 âˆ§ color P â‰  color O} âˆª
      {P : EuclideanSpace â„ (Fin 2) | dist P O = 3 * d / 4 âˆ§ color P â‰  color O} âˆª
      {P : EuclideanSpace â„ (Fin 2) | dist P O = d âˆ§ color P â‰  color O} with hB
    have hBfin : B.Finite :=
      ((bad_finite color h O (d / 2)).union (bad_finite color h O (3 * d / 4))).union
        (bad_finite color h O d)
    obtain âŸ¨s, hs1, hs2, hsBâŸ© :=
      exists_Ioo_not_mem (d / 2) (3 * d / 2) (by linarith) ((fun P => dist P G) '' B)
        (hBfin.image _)
    have good : âˆ€ P, (dist P O = d / 2 âˆ¨ dist P O = 3 * d / 4 âˆ¨ dist P O = d) â†’
        dist P G = s â†’ color P = color O := by
      intro P hP hPG
      by_contra hc
      apply hsB
      refine âŸ¨P, ?_, hPGâŸ©
      rcases hP with hP | hP | hP
      Â· exact Or.inl (Or.inl âŸ¨hP, hcâŸ©)
      Â· exact Or.inl (Or.inr âŸ¨hP, hcâŸ©)
      Â· exact Or.inr âŸ¨hP, hcâŸ©
    obtain âŸ¨P1, hP1O, hP1GâŸ© := exists_dist_dist O G (d / 2) s (by linarith) (by linarith)
      (by rw [abs_le]; constructor <;> linarith [hd]) (by linarith [hd])
    obtain âŸ¨P2, hP2O, hP2GâŸ© := exists_dist_dist O G (3 * d / 4) s (by linarith) (by linarith)
      (by rw [abs_le]; constructor <;> linarith [hd]) (by linarith [hd])
    obtain âŸ¨P3, hP3O, hP3GâŸ© := exists_dist_dist O G d s (by linarith) (by linarith)
      (by rw [abs_le]; constructor <;> linarith [hd]) (by linarith [hd])
    have h12 : P1 â‰  P2 := by
      intro heq; rw [heq] at hP1O; linarith
    have h13 : P1 â‰  P3 := by
      intro heq; rw [heq] at hP1O; linarith
    have h23 : P2 â‰  P3 := by
      intro heq; rw [heq] at hP2O; linarith
    have c1 := good P1 (Or.inl hP1O) hP1G
    have c2 := good P2 (Or.inr (Or.inl hP2O)) hP2G
    have c3 := good P3 (Or.inr (Or.inr hP3O)) hP3G
    have hc := color_center_of_three color h G P1 P2 P3 h12 h13 h23
      (by rw [hP1G, hP2G]) (by rw [hP1G, hP3G]) (by rw [c1, c2]) (by rw [c1, c3])
    rw [hc, c1]
  exact âŸ¨color 0, fun P => key 0 PâŸ©

#print axioms putnam_2025_b1
