import Mathlib

open Affine EuclideanGeometry

/--
Suppose that each point in the plane is colored either red or green, subject to the following
condition: For every three noncollinear points $A$, $B$, $C$ of the same color, the center of the
circle passing through $A$, $B$, $C$ is also this color. Prove that all points of the plane are the
same color.
-/
lemma color_center_of_three
    (color : EuclideanSpace ℝ (Fin 2) → Bool)
    (h : ∀ (s : Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2),
      (∀ i j : Fin 3, color (s.points i) = color (s.points j)) →
      color s.circumcenter = color (s.points 0))
    (O A B C : EuclideanSpace ℝ (Fin 2))
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hB : dist B O = dist A O) (hC : dist C O = dist A O)
    (cB : color B = color A) (cC : color C = color A) :
    color O = color A := by
  have hcos : Cospherical ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨O, dist A O, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with h1 | h1 | h1
    · rw [h1]
    · rw [h1]; exact hB
    · rw [h1]; exact hC
  have hind := hcos.affineIndependent_of_ne hAB hAC hBC
  let s : Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨![A, B, C], hind⟩
  have hspan : affineSpan ℝ (Set.range s.points) = ⊤ := by
    have : AffineIndependent ℝ s.points := s.independent
    rw [this.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp
  have hO : O = s.circumcenter :=
    s.eq_circumcenter_of_dist_eq (by rw [hspan]; simp) (r := dist A O)
      (by intro i; fin_cases i <;> simp [s, hB, hC])
  have hcol : ∀ i j : Fin 3, color (s.points i) = color (s.points j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [s, cB, cC]
  have := h s hcol
  rw [hO]
  exact this

lemma bad_finite
    (color : EuclideanSpace ℝ (Fin 2) → Bool)
    (h : ∀ (s : Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2),
      (∀ i j : Fin 3, color (s.points i) = color (s.points j)) →
      color s.circumcenter = color (s.points 0))
    (O : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    {P : EuclideanSpace ℝ (Fin 2) | dist P O = t ∧ color P ≠ color O}.Finite := by
  by_contra hinf
  obtain ⟨u, hu, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf 3
  obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := Finset.card_eq_three.mp hcard
  have hA : A ∈ {P : EuclideanSpace ℝ (Fin 2) | dist P O = t ∧ color P ≠ color O} :=
    hu (by simp)
  have hB : B ∈ {P : EuclideanSpace ℝ (Fin 2) | dist P O = t ∧ color P ≠ color O} :=
    hu (by simp)
  have hC : C ∈ {P : EuclideanSpace ℝ (Fin 2) | dist P O = t ∧ color P ≠ color O} :=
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

lemma exists_dist_dist (O G : EuclideanSpace ℝ (Fin 2)) (t s : ℝ)
    (ht : 0 ≤ t) (hs : 0 ≤ s)
    (h1 : |t - dist O G| ≤ s) (h2 : s ≤ t + dist O G) :
    ∃ P : EuclideanSpace ℝ (Fin 2), dist P O = t ∧ dist P G = s := by
  have hsq : ∀ (P Q : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 ≤ r →
      (P 0 - Q 0)^2 + (P 1 - Q 1)^2 = r^2 → dist P Q = r := by
    intro P Q r hr h
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, h]
    exact Real.sqrt_sq hr
  have hd2 : (dist O G)^2 = (G 0 - O 0)^2 + (G 1 - O 1)^2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
      Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]; ring
  have hOG : dist O G = 0 → O = G := dist_eq_zero.mp
  have hd0 : 0 ≤ dist O G := dist_nonneg
  generalize dist O G = d at hd2 h1 h2 hOG hd0
  rcases eq_or_lt_of_le hd0 with h0 | hpos
  · have hOG' := hOG h0.symm
    have hst : s = t := by
      rw [← h0] at h1 h2
      have : |t - 0| = t := by rw [sub_zero]; exact abs_of_nonneg ht
      linarith
    rw [← hOG']
    have hP : dist (!₂[O 0 + t, O 1] : EuclideanSpace ℝ (Fin 2)) O = t := by
      apply hsq _ _ _ ht
      simp <;> ring
    exact ⟨_, hP, by rw [hst]; exact hP⟩
  · have hs2a : (t - d)^2 ≤ s^2 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
    have hs2b : s^2 ≤ (t + d)^2 := pow_le_pow_left₀ hs h2 2
    have hX1 : t^2 + d^2 - s^2 ≤ 2*t*d := by nlinarith
    have hX2 : -(2*t*d) ≤ t^2 + d^2 - s^2 := by nlinarith
    have hprod := mul_nonneg (sub_nonneg.2 hX1) (sub_nonneg.2 hX2)
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c * d^2 = (t^2 + d^2 - s^2)/2 :=
      ⟨(t^2 + d^2 - s^2)/(2*d^2), by field_simp⟩
    have hmul : 0 ≤ (t^2 - c^2*d^2) * d^2 := by
      have : (t^2 - c^2*d^2) * d^2 = t^2*d^2 - (c*d^2)^2 := by ring
      rw [this, hc]
      nlinarith [hprod]
    have hnn : 0 ≤ t^2 - c^2*d^2 := by
      by_contra hneg
      push_neg at hneg
      have := mul_neg_of_neg_of_pos hneg (pow_pos hpos 2)
      linarith
    obtain ⟨e, he⟩ : ∃ e : ℝ, e^2 * d^2 = t^2 - c^2*d^2 :=
      ⟨Real.sqrt (t^2 - c^2*d^2) / d, by
        rw [div_pow, Real.sq_sqrt hnn]; field_simp⟩
    refine ⟨!₂[O 0 + c*(G 0 - O 0) - e*(G 1 - O 1),
      O 1 + c*(G 1 - O 1) + e*(G 0 - O 0)], ?_, ?_⟩
    · apply hsq _ _ _ ht
      simp
      linear_combination (-(c^2+e^2)) * hd2 + he
    · apply hsq _ _ _ hs
      simp
      linear_combination (-((c-1)^2+e^2)) * hd2 + he - 2 * hc

lemma exists_Ioo_not_mem (a b : ℝ) (hab : a < b) (S : Set ℝ) (hS : S.Finite) :
    ∃ s, a < s ∧ s < b ∧ s ∉ S := by
  have h : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
  obtain ⟨s, hs, hns⟩ := (h.diff hS).nonempty
  exact ⟨s, hs.1, hs.2, hns⟩

theorem putnam_2025_b1
    (color : EuclideanSpace ℝ (Fin 2) → Bool)
    (h : ∀ (s : Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2),
      (∀ i j : Fin 3, color (s.points i) = color (s.points j)) →
      color s.circumcenter = color (s.points 0)) :
    ∃ c : Bool, ∀ P : EuclideanSpace ℝ (Fin 2), color P = c := by
  have key : ∀ O G : EuclideanSpace ℝ (Fin 2), color G = color O := by
    intro O G
    by_cases hGO : G = O
    · rw [hGO]
    have hdpos : 0 < dist O G := dist_pos.mpr (Ne.symm hGO)
    set d := dist O G with hd
    set B := {P : EuclideanSpace ℝ (Fin 2) | dist P O = d / 2 ∧ color P ≠ color O} ∪
      {P : EuclideanSpace ℝ (Fin 2) | dist P O = 3 * d / 4 ∧ color P ≠ color O} ∪
      {P : EuclideanSpace ℝ (Fin 2) | dist P O = d ∧ color P ≠ color O} with hB
    have hBfin : B.Finite :=
      ((bad_finite color h O (d / 2)).union (bad_finite color h O (3 * d / 4))).union
        (bad_finite color h O d)
    obtain ⟨s, hs1, hs2, hsB⟩ :=
      exists_Ioo_not_mem (d / 2) (3 * d / 2) (by linarith) ((fun P => dist P G) '' B)
        (hBfin.image _)
    have good : ∀ P, (dist P O = d / 2 ∨ dist P O = 3 * d / 4 ∨ dist P O = d) →
        dist P G = s → color P = color O := by
      intro P hP hPG
      by_contra hc
      apply hsB
      refine ⟨P, ?_, hPG⟩
      rcases hP with hP | hP | hP
      · exact Or.inl (Or.inl ⟨hP, hc⟩)
      · exact Or.inl (Or.inr ⟨hP, hc⟩)
      · exact Or.inr ⟨hP, hc⟩
    obtain ⟨P1, hP1O, hP1G⟩ := exists_dist_dist O G (d / 2) s (by linarith) (by linarith)
      (by rw [abs_le]; constructor <;> linarith [hd]) (by linarith [hd])
    obtain ⟨P2, hP2O, hP2G⟩ := exists_dist_dist O G (3 * d / 4) s (by linarith) (by linarith)
      (by rw [abs_le]; constructor <;> linarith [hd]) (by linarith [hd])
    obtain ⟨P3, hP3O, hP3G⟩ := exists_dist_dist O G d s (by linarith) (by linarith)
      (by rw [abs_le]; constructor <;> linarith [hd]) (by linarith [hd])
    have h12 : P1 ≠ P2 := by
      intro heq; rw [heq] at hP1O; linarith
    have h13 : P1 ≠ P3 := by
      intro heq; rw [heq] at hP1O; linarith
    have h23 : P2 ≠ P3 := by
      intro heq; rw [heq] at hP2O; linarith
    have c1 := good P1 (Or.inl hP1O) hP1G
    have c2 := good P2 (Or.inr (Or.inl hP2O)) hP2G
    have c3 := good P3 (Or.inr (Or.inr hP3O)) hP3G
    have hc := color_center_of_three color h G P1 P2 P3 h12 h13 h23
      (by rw [hP1G, hP2G]) (by rw [hP1G, hP3G]) (by rw [c1, c2]) (by rw [c1, c3])
    rw [hc, c1]
  exact ⟨color 0, fun P => key 0 P⟩

#print axioms putnam_2025_b1
