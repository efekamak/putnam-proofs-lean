import Mathlib

/--
Let $v_1, \ldots, v_{12}$ be unit vectors in $\mathbb{R}^3$ from the origin to the vertices of a regular icosahedron. Show that for every vector $v \in \mathbb{R}^3$ and every $\epsilon > 0$, there exist integers $a_1, \ldots, a_{12}$ such that $\|a_1v_1 + \cdots + a_{12}v_{12} - v\| < ε$.
-/
lemma golden_dense (r ε : ℝ) (hε : 0 < ε) :
    ∃ m n : ℤ, |(m : ℝ) + n * ((1 + √5) / 2) - r| < ε := by
  have hirr : Irrational (1 / Real.goldenRatio) := by
    first
      | (rw [one_div]; exact Real.goldenRatio_irrational.inv)
      | (rw [one_div]; exact goldenRatio_irrational.inv)
      | (rw [one_div]; exact Real.gold_irrational.inv)
      | (rw [one_div]; exact gold_irrational.inv)
  have hd : Dense (AddSubgroup.closure {(1:ℝ), Real.goldenRatio} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.2 hirr
  obtain ⟨y, hy, hlt⟩ := hd.exists_dist_lt r hε
  obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.1 hy
  refine ⟨m, n, ?_⟩
  rw [Real.dist_eq] at hlt
  simp only [zsmul_eq_mul, mul_one] at hlt
  rw [abs_sub_comm] at hlt
  first | exact hlt | simpa [Real.goldenRatio] using hlt
lemma approx (t : ℝ) (ht : t ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (hε : 0 < ε) :
    ∃ m n : Fin 3 → ℤ,
      ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm
          (fun j => t * ((m j : ℝ) + n j * ((1 + √5) / 2))) - x‖ < ε := by
  have ht' : 0 < |t| := abs_pos.mpr ht
  have key : ∀ j, ∃ p : ℤ × ℤ,
      |((p.1 : ℤ) : ℝ) + (p.2 : ℝ) * ((1 + √5) / 2) - x j / t| < ε / (2 * |t|) := by
    intro j
    obtain ⟨m, n, h⟩ := golden_dense (x j / t) (ε / (2 * |t|))
      (div_pos hε (by linarith))
    exact ⟨(m, n), h⟩
  choose p hp using key
  refine ⟨fun j => (p j).1, fun j => (p j).2, ?_⟩
  have hcoord : ∀ j, ‖((WithLp.equiv 2 (Fin 3 → ℝ)).symm
          (fun j => t * (((p j).1 : ℝ) + ((p j).2 : ℝ) * ((1 + √5) / 2))) - x) j‖ < ε / 2 := by
    intro j
    have this : ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
          (fun j => t * (((p j).1 : ℝ) + ((p j).2 : ℝ) * ((1 + √5) / 2))) - x) j
          = t * (((p j).1 : ℝ) + ((p j).2 : ℝ) * ((1 + √5) / 2)) - x j := by
      simp
    rw [this, Real.norm_eq_abs]
    have h1 := hp j
    have h2 : t * (((p j).1 : ℝ) + ((p j).2 : ℝ) * ((1 + √5) / 2)) - x j
        = t * (((p j).1 : ℝ) + ((p j).2 : ℝ) * ((1 + √5) / 2) - x j / t) := by
      field_simp
    rw [h2, abs_mul]
    calc |t| * |((p j).1 : ℝ) + ((p j).2 : ℝ) * ((1 + √5) / 2) - x j / t|
        < |t| * (ε / (2 * |t|)) := mul_lt_mul_of_pos_left h1 ht'
      _ = ε / 2 := by field_simp
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hε, Fin.sum_univ_three]
  have h0 := pow_lt_pow_left₀ (hcoord 0) (norm_nonneg _) two_ne_zero
  have h1 := pow_lt_pow_left₀ (hcoord 1) (norm_nonneg _) two_ne_zero
  have h2 := pow_lt_pow_left₀ (hcoord 2) (norm_nonneg _) two_ne_zero
  have hε2 : 0 < ε ^ 2 := by positivity
  nlinarith
lemma combo (u : Fin 12 → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (h1 : u 0 - u 1 = t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    (h2 : u 4 + u 5 = (t * ((1 + √5) / 2)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    (h3 : u 8 - u 9 = t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    (h4 : u 0 + u 1 = (t * ((1 + √5) / 2)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    (h5 : u 4 - u 5 = t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    (h6 : u 8 + u 9 = (t * ((1 + √5) / 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    (m n : Fin 3 → ℤ) :
    ∃ a : Fin 12 → ℤ, ∑ i, a i • u i =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (fun j => t * ((m j : ℝ) + n j * ((1 + √5) / 2))) := by
  refine ⟨![m 0 + n 1, n 1 - m 0, 0, 0, m 2 + n 0, n 0 - m 2, 0, 0, m 1 + n 2, n 2 - m 1, 0, 0], ?_⟩
  have key : (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (fun j => t * ((m j : ℝ) + n j * ((1 + √5) / 2))) =
      (m 0 : ℝ) • (t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      + (m 1 : ℝ) • (t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      + (m 2 : ℝ) • (t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      + (n 0 : ℝ) • ((t * ((1 + √5) / 2)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      + (n 1 : ℝ) • ((t * ((1 + √5) / 2)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      + (n 2 : ℝ) • ((t * ((1 + √5) / 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    ext j
    fin_cases j <;>
    first
      | (simp; done)
      | (simp; ring1)
      | (simp [EuclideanSpace.single, Pi.single_apply]; done)
      | (simp [EuclideanSpace.single, Pi.single_apply]; ring1)
      | (simp [PiLp.single_apply]; done)
      | (simp [PiLp.single_apply]; ring1)
  rw [key, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6]
  simp [Fin.sum_univ_succ]
  try simp only [← Int.cast_smul_eq_zsmul ℝ]
  push_cast
  module

lemma axes_dense (u : Fin 12 → EuclideanSpace ℝ (Fin 3)) (t : ℝ) (ht : t ≠ 0)
    (h1 : u 0 - u 1 = t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    (h2 : u 4 + u 5 = (t * ((1 + √5) / 2)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    (h3 : u 8 - u 9 = t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    (h4 : u 0 + u 1 = (t * ((1 + √5) / 2)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    (h5 : u 4 - u 5 = t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    (h6 : u 8 + u 9 = (t * ((1 + √5) / 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    (x : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : Fin 12 → ℤ, ‖∑ i, a i • u i - x‖ < ε := by
  obtain ⟨m, n, hmn⟩ := approx t ht x ε hε
  obtain ⟨a, ha⟩ := combo u t h1 h2 h3 h4 h5 h6 m n
  exact ⟨a, by rw [ha]; exact hmn⟩

-- The explicit icosahedron vectors satisfy the axis relations with t = 2/s.
lemma icosa_relations (u : Fin 12 → EuclideanSpace ℝ (Fin 3))
    (hu :
      letI φ : ℝ := (1 + √5) / 2
      letI e : (Fin 3 → ℝ) ≃ EuclideanSpace ℝ (Fin 3) := (WithLp.equiv _ _).symm
      letI s := √(1 + φ ^ 2)
      u = s⁻¹ • e ∘ ![![1, φ, 0], ![-1,  φ,  0], ![ 1, -φ,  0], ![-1, -φ,  0],
                          ![φ, 0, 1], ![ φ,  0, -1], ![-φ,  0,  1], ![-φ,  0, -1],
                          ![0, 1, φ], ![ 0, -1,  φ], ![ 0,  1, -φ], ![ 0, -1, -φ]]) :
    (2 * (√(1 + ((1 + √5) / 2) ^ 2))⁻¹) ≠ 0 ∧
    u 0 - u 1 = (2 * (√(1 + ((1 + √5) / 2) ^ 2))⁻¹) •
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∧
    u 4 + u 5 = ((2 * (√(1 + ((1 + √5) / 2) ^ 2))⁻¹) * ((1 + √5) / 2)) •
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∧
    u 8 - u 9 = (2 * (√(1 + ((1 + √5) / 2) ^ 2))⁻¹) •
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∧
    u 0 + u 1 = ((2 * (√(1 + ((1 + √5) / 2) ^ 2))⁻¹) * ((1 + √5) / 2)) •
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∧
    u 4 - u 5 = (2 * (√(1 + ((1 + √5) / 2) ^ 2))⁻¹) •
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∧
    u 8 + u 9 = ((2 * (√(1 + ((1 + √5) / 2) ^ 2))⁻¹) * ((1 + √5) / 2)) •
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  have hs : 0 < √(1 + ((1 + √5) / 2) ^ 2) := Real.sqrt_pos.2 (by positivity)
  obtain rfl : u = _ := hu
  refine ⟨mul_ne_zero two_ne_zero (inv_ne_zero hs.ne'), ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    ext j
    fin_cases j <;>
    first
      | (simp [EuclideanSpace.single_apply] <;> ring)
      | (simp [EuclideanSpace.single, Pi.single_apply] <;> ring)
      | (simp [PiLp.single_apply] <;> ring)
      | (simp <;> ring)

theorem putnam_2023_a4
    (v : Fin 12 → EuclideanSpace ℝ (Fin 3))
    (hv :
      letI φ : ℝ := (1 + √5) / 2
      letI e : (Fin 3 → ℝ) ≃ EuclideanSpace ℝ (Fin 3) := (WithLp.equiv _ _).symm
      letI s := √(1 + φ ^ 2)
      ∃ g : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      g ∘ v = s⁻¹ • e ∘ ![![1, φ, 0], ![-1,  φ,  0], ![ 1, -φ,  0], ![-1, -φ,  0],
                          ![φ, 0, 1], ![ φ,  0, -1], ![-φ,  0,  1], ![-φ,  0, -1],
                          ![0, 1, φ], ![ 0, -1,  φ], ![ 0,  1, -φ], ![ 0, -1, -φ]])
    (w : EuclideanSpace ℝ (Fin 3))
    (ε : ℝ) (hε : ε > 0) :
    ∃ a : Fin 12 → ℤ, ‖∑ i, a i • v i - w‖ < ε := by
  obtain ⟨g, hg⟩ := hv
  obtain ⟨ht, h1, h2, h3, h4, h5, h6⟩ := icosa_relations (g ∘ v) hg
  obtain ⟨a, ha⟩ := axes_dense (g ∘ v) _ ht h1 h2 h3 h4 h5 h6 (g w) ε hε
  refine ⟨a, ?_⟩
  have key : g (∑ i, a i • v i - w) = ∑ i, a i • (g ∘ v) i - g w := by
    simp [map_sub, map_sum, map_zsmul, Function.comp_apply]
  rw [← LinearIsometryEquiv.norm_map g, key]
  exact ha

#print axioms putnam_2023_a4
