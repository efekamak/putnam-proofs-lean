import Mathlib

/--
Let $v_1, \ldots, v_{12}$ be unit vectors in $\mathbb{R}^3$ from the origin to the vertices of a regular icosahedron. Show that for every vector $v \in \mathbb{R}^3$ and every $\epsilon > 0$, there exist integers $a_1, \ldots, a_{12}$ such that $\|a_1v_1 + \cdots + a_{12}v_{12} - v\| < Îµ$.
-/
lemma golden_dense (r Îµ : â„) (hÎµ : 0 < Îµ) :
    âˆƒ m n : â„¤, |(m : â„) + n * ((1 + âˆš5) / 2) - r| < Îµ := by
  have hirr : Irrational (1 / Real.goldenRatio) := by
    first
      | (rw [one_div]; exact Real.goldenRatio_irrational.inv)
      | (rw [one_div]; exact goldenRatio_irrational.inv)
      | (rw [one_div]; exact Real.gold_irrational.inv)
      | (rw [one_div]; exact gold_irrational.inv)
  have hd : Dense (AddSubgroup.closure {(1:â„), Real.goldenRatio} : Set â„) :=
    dense_addSubgroupClosure_pair_iff.2 hirr
  obtain âŸ¨y, hy, hltâŸ© := hd.exists_dist_lt r hÎµ
  obtain âŸ¨m, n, rflâŸ© := AddSubgroup.mem_closure_pair.1 hy
  refine âŸ¨m, n, ?_âŸ©
  rw [Real.dist_eq] at hlt
  simp only [zsmul_eq_mul, mul_one] at hlt
  rw [abs_sub_comm] at hlt
  first | exact hlt | simpa [Real.goldenRatio] using hlt
lemma approx (t : â„) (ht : t â‰  0) (x : EuclideanSpace â„ (Fin 3)) (Îµ : â„) (hÎµ : 0 < Îµ) :
    âˆƒ m n : Fin 3 â†’ â„¤,
      â€–(WithLp.equiv 2 (Fin 3 â†’ â„)).symm
          (fun j => t * ((m j : â„) + n j * ((1 + âˆš5) / 2))) - xâ€– < Îµ := by
  have ht' : 0 < |t| := abs_pos.mpr ht
  have key : âˆ€ j, âˆƒ p : â„¤ Ã— â„¤,
      |((p.1 : â„¤) : â„) + (p.2 : â„) * ((1 + âˆš5) / 2) - x j / t| < Îµ / (2 * |t|) := by
    intro j
    obtain âŸ¨m, n, hâŸ© := golden_dense (x j / t) (Îµ / (2 * |t|))
      (div_pos hÎµ (by linarith))
    exact âŸ¨(m, n), hâŸ©
  choose p hp using key
  refine âŸ¨fun j => (p j).1, fun j => (p j).2, ?_âŸ©
  have hcoord : âˆ€ j, â€–((WithLp.equiv 2 (Fin 3 â†’ â„)).symm
          (fun j => t * (((p j).1 : â„) + ((p j).2 : â„) * ((1 + âˆš5) / 2))) - x) jâ€– < Îµ / 2 := by
    intro j
    have this : ((WithLp.equiv 2 (Fin 3 â†’ â„)).symm
          (fun j => t * (((p j).1 : â„) + ((p j).2 : â„) * ((1 + âˆš5) / 2))) - x) j
          = t * (((p j).1 : â„) + ((p j).2 : â„) * ((1 + âˆš5) / 2)) - x j := by
      simp
    rw [this, Real.norm_eq_abs]
    have h1 := hp j
    have h2 : t * (((p j).1 : â„) + ((p j).2 : â„) * ((1 + âˆš5) / 2)) - x j
        = t * (((p j).1 : â„) + ((p j).2 : â„) * ((1 + âˆš5) / 2) - x j / t) := by
      field_simp
    rw [h2, abs_mul]
    calc |t| * |((p j).1 : â„) + ((p j).2 : â„) * ((1 + âˆš5) / 2) - x j / t|
        < |t| * (Îµ / (2 * |t|)) := mul_lt_mul_of_pos_left h1 ht'
      _ = Îµ / 2 := by field_simp
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hÎµ, Fin.sum_univ_three]
  have h0 := pow_lt_pow_leftâ‚€ (hcoord 0) (norm_nonneg _) two_ne_zero
  have h1 := pow_lt_pow_leftâ‚€ (hcoord 1) (norm_nonneg _) two_ne_zero
  have h2 := pow_lt_pow_leftâ‚€ (hcoord 2) (norm_nonneg _) two_ne_zero
  have hÎµ2 : 0 < Îµ ^ 2 := by positivity
  nlinarith
lemma combo (u : Fin 12 â†’ EuclideanSpace â„ (Fin 3)) (t : â„)
    (h1 : u 0 - u 1 = t â€¢ EuclideanSpace.single (0 : Fin 3) (1 : â„))
    (h2 : u 4 + u 5 = (t * ((1 + âˆš5) / 2)) â€¢ EuclideanSpace.single (0 : Fin 3) (1 : â„))
    (h3 : u 8 - u 9 = t â€¢ EuclideanSpace.single (1 : Fin 3) (1 : â„))
    (h4 : u 0 + u 1 = (t * ((1 + âˆš5) / 2)) â€¢ EuclideanSpace.single (1 : Fin 3) (1 : â„))
    (h5 : u 4 - u 5 = t â€¢ EuclideanSpace.single (2 : Fin 3) (1 : â„))
    (h6 : u 8 + u 9 = (t * ((1 + âˆš5) / 2)) â€¢ EuclideanSpace.single (2 : Fin 3) (1 : â„))
    (m n : Fin 3 â†’ â„¤) :
    âˆƒ a : Fin 12 â†’ â„¤, âˆ‘ i, a i â€¢ u i =
      (WithLp.equiv 2 (Fin 3 â†’ â„)).symm
        (fun j => t * ((m j : â„) + n j * ((1 + âˆš5) / 2))) := by
  refine âŸ¨![m 0 + n 1, n 1 - m 0, 0, 0, m 2 + n 0, n 0 - m 2, 0, 0, m 1 + n 2, n 2 - m 1, 0, 0], ?_âŸ©
  have key : (WithLp.equiv 2 (Fin 3 â†’ â„)).symm
        (fun j => t * ((m j : â„) + n j * ((1 + âˆš5) / 2))) =
      (m 0 : â„) â€¢ (t â€¢ EuclideanSpace.single (0 : Fin 3) (1 : â„))
      + (m 1 : â„) â€¢ (t â€¢ EuclideanSpace.single (1 : Fin 3) (1 : â„))
      + (m 2 : â„) â€¢ (t â€¢ EuclideanSpace.single (2 : Fin 3) (1 : â„))
      + (n 0 : â„) â€¢ ((t * ((1 + âˆš5) / 2)) â€¢ EuclideanSpace.single (0 : Fin 3) (1 : â„))
      + (n 1 : â„) â€¢ ((t * ((1 + âˆš5) / 2)) â€¢ EuclideanSpace.single (1 : Fin 3) (1 : â„))
      + (n 2 : â„) â€¢ ((t * ((1 + âˆš5) / 2)) â€¢ EuclideanSpace.single (2 : Fin 3) (1 : â„)) := by
    ext j
    fin_cases j <;>
    first
      | (simp; done)
      | (simp; ring1)
      | (simp [EuclideanSpace.single, Pi.single_apply]; done)
      | (simp [EuclideanSpace.single, Pi.single_apply]; ring1)
      | (simp [PiLp.single_apply]; done)
      | (simp [PiLp.single_apply]; ring1)
  rw [key, â† h1, â† h2, â† h3, â† h4, â† h5, â† h6]
  simp [Fin.sum_univ_succ]
  try simp only [â† Int.cast_smul_eq_zsmul â„]
  push_cast
  module

lemma axes_dense (u : Fin 12 â†’ EuclideanSpace â„ (Fin 3)) (t : â„) (ht : t â‰  0)
    (h1 : u 0 - u 1 = t â€¢ EuclideanSpace.single (0 : Fin 3) (1 : â„))
    (h2 : u 4 + u 5 = (t * ((1 + âˆš5) / 2)) â€¢ EuclideanSpace.single (0 : Fin 3) (1 : â„))
    (h3 : u 8 - u 9 = t â€¢ EuclideanSpace.single (1 : Fin 3) (1 : â„))
    (h4 : u 0 + u 1 = (t * ((1 + âˆš5) / 2)) â€¢ EuclideanSpace.single (1 : Fin 3) (1 : â„))
    (h5 : u 4 - u 5 = t â€¢ EuclideanSpace.single (2 : Fin 3) (1 : â„))
    (h6 : u 8 + u 9 = (t * ((1 + âˆš5) / 2)) â€¢ EuclideanSpace.single (2 : Fin 3) (1 : â„))
    (x : EuclideanSpace â„ (Fin 3)) (Îµ : â„) (hÎµ : 0 < Îµ) :
    âˆƒ a : Fin 12 â†’ â„¤, â€–âˆ‘ i, a i â€¢ u i - xâ€– < Îµ := by
  obtain âŸ¨m, n, hmnâŸ© := approx t ht x Îµ hÎµ
  obtain âŸ¨a, haâŸ© := combo u t h1 h2 h3 h4 h5 h6 m n
  exact âŸ¨a, by rw [ha]; exact hmnâŸ©

-- The explicit icosahedron vectors satisfy the axis relations with t = 2/s.
lemma icosa_relations (u : Fin 12 â†’ EuclideanSpace â„ (Fin 3))
    (hu :
      letI Ï† : â„ := (1 + âˆš5) / 2
      letI e : (Fin 3 â†’ â„) â‰ƒ EuclideanSpace â„ (Fin 3) := (WithLp.equiv _ _).symm
      letI s := âˆš(1 + Ï† ^ 2)
      u = sâ»Â¹ â€¢ e âˆ˜ ![![1, Ï†, 0], ![-1,  Ï†,  0], ![ 1, -Ï†,  0], ![-1, -Ï†,  0],
                          ![Ï†, 0, 1], ![ Ï†,  0, -1], ![-Ï†,  0,  1], ![-Ï†,  0, -1],
                          ![0, 1, Ï†], ![ 0, -1,  Ï†], ![ 0,  1, -Ï†], ![ 0, -1, -Ï†]]) :
    (2 * (âˆš(1 + ((1 + âˆš5) / 2) ^ 2))â»Â¹) â‰  0 âˆ§
    u 0 - u 1 = (2 * (âˆš(1 + ((1 + âˆš5) / 2) ^ 2))â»Â¹) â€¢
      EuclideanSpace.single (0 : Fin 3) (1 : â„) âˆ§
    u 4 + u 5 = ((2 * (âˆš(1 + ((1 + âˆš5) / 2) ^ 2))â»Â¹) * ((1 + âˆš5) / 2)) â€¢
      EuclideanSpace.single (0 : Fin 3) (1 : â„) âˆ§
    u 8 - u 9 = (2 * (âˆš(1 + ((1 + âˆš5) / 2) ^ 2))â»Â¹) â€¢
      EuclideanSpace.single (1 : Fin 3) (1 : â„) âˆ§
    u 0 + u 1 = ((2 * (âˆš(1 + ((1 + âˆš5) / 2) ^ 2))â»Â¹) * ((1 + âˆš5) / 2)) â€¢
      EuclideanSpace.single (1 : Fin 3) (1 : â„) âˆ§
    u 4 - u 5 = (2 * (âˆš(1 + ((1 + âˆš5) / 2) ^ 2))â»Â¹) â€¢
      EuclideanSpace.single (2 : Fin 3) (1 : â„) âˆ§
    u 8 + u 9 = ((2 * (âˆš(1 + ((1 + âˆš5) / 2) ^ 2))â»Â¹) * ((1 + âˆš5) / 2)) â€¢
      EuclideanSpace.single (2 : Fin 3) (1 : â„) := by
  have hs : 0 < âˆš(1 + ((1 + âˆš5) / 2) ^ 2) := Real.sqrt_pos.2 (by positivity)
  obtain rfl : u = _ := hu
  refine âŸ¨mul_ne_zero two_ne_zero (inv_ne_zero hs.ne'), ?_, ?_, ?_, ?_, ?_, ?_âŸ©
  all_goals
    ext j
    fin_cases j <;>
    first
      | (simp [EuclideanSpace.single_apply] <;> ring)
      | (simp [EuclideanSpace.single, Pi.single_apply] <;> ring)
      | (simp [PiLp.single_apply] <;> ring)
      | (simp <;> ring)

theorem putnam_2023_a4
    (v : Fin 12 â†’ EuclideanSpace â„ (Fin 3))
    (hv :
      letI Ï† : â„ := (1 + âˆš5) / 2
      letI e : (Fin 3 â†’ â„) â‰ƒ EuclideanSpace â„ (Fin 3) := (WithLp.equiv _ _).symm
      letI s := âˆš(1 + Ï† ^ 2)
      âˆƒ g : EuclideanSpace â„ (Fin 3) â‰ƒâ‚—áµ¢[â„] EuclideanSpace â„ (Fin 3),
      g âˆ˜ v = sâ»Â¹ â€¢ e âˆ˜ ![![1, Ï†, 0], ![-1,  Ï†,  0], ![ 1, -Ï†,  0], ![-1, -Ï†,  0],
                          ![Ï†, 0, 1], ![ Ï†,  0, -1], ![-Ï†,  0,  1], ![-Ï†,  0, -1],
                          ![0, 1, Ï†], ![ 0, -1,  Ï†], ![ 0,  1, -Ï†], ![ 0, -1, -Ï†]])
    (w : EuclideanSpace â„ (Fin 3))
    (Îµ : â„) (hÎµ : Îµ > 0) :
    âˆƒ a : Fin 12 â†’ â„¤, â€–âˆ‘ i, a i â€¢ v i - wâ€– < Îµ := by
  obtain âŸ¨g, hgâŸ© := hv
  obtain âŸ¨ht, h1, h2, h3, h4, h5, h6âŸ© := icosa_relations (g âˆ˜ v) hg
  obtain âŸ¨a, haâŸ© := axes_dense (g âˆ˜ v) _ ht h1 h2 h3 h4 h5 h6 (g w) Îµ hÎµ
  refine âŸ¨a, ?_âŸ©
  have key : g (âˆ‘ i, a i â€¢ v i - w) = âˆ‘ i, a i â€¢ (g âˆ˜ v) i - g w := by
    simp [map_sub, map_sum, map_zsmul, Function.comp_apply]
  rw [â† LinearIsometryEquiv.norm_map g, key]
  exact ha

#print axioms putnam_2023_a4
