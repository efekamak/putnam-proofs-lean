import Mathlib

open MeasureTheory
open scoped ENNReal
open scoped EuclideanGeometry

-- The answer below is PutnamBench's reference answer, given to the prover.
noncomputable abbrev putnam_2024_a5_solution : Set ℝ := {0}
/--
Consider a circle $\Omega$ with radius $9$ and center at the origin $(0, 0)$ and a disk $\Delta$ with radius $1$ and center at $(r, 0)$ where $0 \le r \le 8$. Two points $P$ and $Q$ are chosen independently and uniformly at random
on $\Omega$. Which value(s) of $r$ minimize the probability that the chord $\overline{PQ}$ intersects $\Delta$?
-/
-- Point on the radius-9 circle at parameter `s`.
noncomputable def circPt (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![9 * Real.cos (2 * Real.pi * s), 9 * Real.sin (2 * Real.pi * s)]

-- Centre of the small disk.
noncomputable def ctr (r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![r, 0]

-- The explicit (trigonometric) event set.
noncomputable def T (r : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Set.Icc (0:ℝ) 1 ∧ p.2 ∈ Set.Icc (0:ℝ) 1 ∧
    |r * Real.cos (Real.pi * (p.1 + p.2)) - 9 * Real.cos (Real.pi * (p.2 - p.1))| ≤ 1}

-- Line through two distinct circle points meets the unit sphere at (r,0) iff distance ≤ 1.
lemma line_iff (r s t : ℝ) (hst : Real.sin (Real.pi * (t - s)) ≠ 0) :
    ((line[ℝ, circPt s, circPt t] : Set (EuclideanSpace ℝ (Fin 2)))
      ∩ Metric.sphere (ctr r) 1 ≠ ∅) ↔
    |r * Real.cos (Real.pi * (s + t)) - 9 * Real.cos (Real.pi * (t - s))| ≤ 1 := by
  have key : ∀ x, x ∈ line[ℝ, circPt s, circPt t] ↔
      ∃ c : ℝ, c • (circPt t - circPt s) = x - circPt s := by
    intro x
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem
      (left_mem_affineSpan_pair ℝ (circPt s) (circPt t)), direction_affineSpan,
      vectorSpan_pair_rev, Submodule.mem_span_singleton]
    simp only [vsub_eq_sub]
  have hP0 : ∀ u, circPt u 0 = 9 * Real.cos (2 * Real.pi * u) := fun u => by simp [circPt]
  have hP1 : ∀ u, circPt u 1 = 9 * Real.sin (2 * Real.pi * u) := fun u => by simp [circPt]
  have hC0 : ctr r 0 = r := by simp [ctr]
  have hC1 : ctr r 1 = 0 := by simp [ctr]
  have hd : ∀ c : ℝ, dist (c • (circPt t - circPt s) + circPt s) (ctr r) ^ 2
      = (9 * Real.cos (Real.pi * (t - s)) - r * Real.cos (Real.pi * (s + t))) ^ 2
        + (18 * c * Real.sin (Real.pi * (t - s)) - 9 * Real.sin (Real.pi * (t - s))
            + r * Real.sin (Real.pi * (s + t))) ^ 2 := by
    intro c
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hP0, hP1, hC0, hC1]
    have h1 : 2 * Real.pi * s = Real.pi * (s + t) - Real.pi * (t - s) := by ring
    have h2 : 2 * Real.pi * t = Real.pi * (s + t) + Real.pi * (t - s) := by ring
    rw [h1, h2, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
    linear_combination (81 * Real.cos (Real.pi * (t - s)) ^ 2
      + ((18 * c - 9) * Real.sin (Real.pi * (t - s))) ^ 2 - r ^ 2)
      * Real.sin_sq_add_cos_sq (Real.pi * (s + t))
  rw [← Set.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨x, hx, hxs⟩
    obtain ⟨c, hc⟩ := (key x).1 hx
    have hx' : x = c • (circPt t - circPt s) + circPt s := by rw [hc]; abel
    have := hd c
    rw [← hx', Metric.mem_sphere.1 hxs] at this
    have hsq := sq_nonneg (18 * c * Real.sin (Real.pi * (t - s)) - 9 * Real.sin (Real.pi * (t - s))
            + r * Real.sin (Real.pi * (s + t)))
    rw [abs_le]
    constructor <;> nlinarith
  · intro h
    rw [abs_le] at h
    obtain ⟨h3, h4⟩ := h
    have h' : (9 * Real.cos (Real.pi * (t - s)) - r * Real.cos (Real.pi * (s + t))) ^ 2 ≤ 1 := by
      nlinarith
    have hw := Real.sq_sqrt (sub_nonneg.2 h')
    generalize Real.sqrt (1 - (9 * Real.cos (Real.pi * (t - s))
      - r * Real.cos (Real.pi * (s + t))) ^ 2) = w at hw
    obtain ⟨c, hc⟩ : ∃ c : ℝ, 18 * c * Real.sin (Real.pi * (t - s))
        - 9 * Real.sin (Real.pi * (t - s)) + r * Real.sin (Real.pi * (s + t)) = w := by
      refine ⟨(w + 9 * Real.sin (Real.pi * (t - s)) - r * Real.sin (Real.pi * (s + t)))
        / (18 * Real.sin (Real.pi * (t - s))), ?_⟩
      rw [show ∀ y : ℝ, 18 * (y / (18 * Real.sin (Real.pi * (t - s))))
        * Real.sin (Real.pi * (t - s)) = y from fun y => by field_simp]
      ring
    refine ⟨c • (circPt t - circPt s) + circPt s, (key _).2 ⟨c, by abel⟩, ?_⟩
    rw [Metric.mem_sphere]
    have := hd c
    rw [hc, hw] at this
    have h0 := dist_nonneg (x := c • (circPt t - circPt s) + circPt s) (y := ctr r)
    nlinarith
lemma diag_null :
    volume {p : ℝ × ℝ | Real.sin (Real.pi * (p.2 - p.1)) = 0} = 0 := by
  have h : {p : ℝ × ℝ | Real.sin (Real.pi * (p.2 - p.1)) = 0} ⊆
      ⋃ n : ℤ, {p : ℝ × ℝ | p.2 - p.1 = (n : ℝ)} := by
    intro p hp
    simp only [Set.mem_setOf_eq] at hp
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hp
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    simp only [Set.mem_setOf_eq]
    have : Real.pi * (p.2 - p.1) = Real.pi * n := by rw [← hn]; ring
    exact mul_left_cancel₀ Real.pi_ne_zero this
  refine measure_mono_null h (measure_iUnion_null fun n => ?_)
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 = (n:ℝ)} :=
    measurableSet_eq_fun (measurable_snd.sub measurable_fst) measurable_const
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have key : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 - p.1 = (n:ℝ)}) = 0 := by
    intro x
    have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 - p.1 = (n:ℝ)} = {x + (n:ℝ)} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [this]
    exact Real.volume_singleton
  exact (lintegral_congr key).trans lintegral_zero
lemma vol_geom_eq (r : ℝ) :
    volume {p : ℝ × ℝ | p.1 ∈ Set.Icc (0:ℝ) 1 ∧ p.2 ∈ Set.Icc (0:ℝ) 1 ∧
      ((line[ℝ, circPt p.1, circPt p.2] : Set (EuclideanSpace ℝ (Fin 2)))
        ∩ Metric.sphere (ctr r) 1 ≠ ∅)} = volume (T r) := by
  have h : ∀ᵐ p : ℝ × ℝ ∂volume, ¬ Real.sin (Real.pi * (p.2 - p.1)) = 0 := by
    rw [ae_iff]
    simp only [not_not]
    exact diag_null
  apply measure_congr
  refine Filter.eventuallyEq_set.mpr ?_
  filter_upwards [h] with p hp
  simp only [T, Set.mem_setOf_eq]
  rw [line_iff r p.1 p.2 hp]
noncomputable def FF (r s u : ℝ) : ℝ≥0∞ :=
  if |r * Real.cos (Real.pi * (2*s+u)) - 9 * Real.cos (Real.pi * u)| ≤ 1 then 1 else 0

noncomputable def GG (r s u : ℝ) : ℝ≥0∞ :=
  if |r * Real.cos (2 * Real.pi * s) - 9 * Real.cos (Real.pi * u)| ≤ 1 then 1 else 0

noncomputable def HH (a : ℝ) : ℝ :=
  (Real.arccos ((a-1)/9) - Real.arccos ((a+1)/9))/Real.pi

noncomputable def DD (x : ℝ) : ℝ := Real.arcsin ((x+1)/9) - Real.arcsin ((x-1)/9)

lemma per_aux (f : ℝ → ℝ≥0∞) (hf : Function.Periodic f 1) (b : ℝ) :
    ∫⁻ x in Set.Icc (0:ℝ) 1, f (x + b) = ∫⁻ x in Set.Icc (0:ℝ) 1, f x := by
  have tr : ∀ (g : ℝ → ℝ≥0∞) (c a d : ℝ),
      ∫⁻ x in Set.Ioc a d, g (x + c) = ∫⁻ x in Set.Ioc (a+c) (d+c), g x := by
    intro g c a d
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_add_right_eq_self ((Set.Ioc (a+c) (d+c)).indicator g) c]
    refine lintegral_congr fun t => ?_
    by_cases h : t ∈ Set.Ioc a d
    · have : t + c ∈ Set.Ioc (a+c) (d+c) := ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Set.indicator_of_mem h, Set.indicator_of_mem this]
    · have : t + c ∉ Set.Ioc (a+c) (d+c) := fun h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem this]
  have split : ∀ (a c d : ℝ), a ≤ c → c ≤ d → ∫⁻ x in Set.Ioc a d, f x
      = (∫⁻ x in Set.Ioc a c, f x) + ∫⁻ x in Set.Ioc c d, f x := by
    intro a c d h1 h2
    have hdis : Disjoint (Set.Ioc a c) (Set.Ioc c d) :=
      Set.disjoint_left.mpr fun x hx hx' => (not_lt.mpr hx.2) hx'.1
    rw [← Set.Ioc_union_Ioc_eq_Ioc h1 h2, lintegral_union measurableSet_Ioc hdis]
  obtain ⟨c, c0, c1, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ ∀ x, f (x + b) = f (x + c) := by
    refine ⟨Int.fract b, Int.fract_nonneg b, (Int.fract_lt_one b).le, fun x => ?_⟩
    have : x + b = (x + Int.fract b) + (⌊b⌋ : ℝ) * 1 := by
      have := Int.fract_add_floor b
      linarith
    rw [this]
    exact hf.int_mul ⌊b⌋ _
  have hI : volume.restrict (Set.Icc (0:ℝ) 1) = volume.restrict (Set.Ioc (0:ℝ) 1) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  have e1 : ∫⁻ x in Set.Ioc (1:ℝ) (c+1), f x = ∫⁻ x in Set.Ioc (0:ℝ) c, f x := by
    have := tr f 1 0 c
    rw [zero_add] at this
    rw [← this]
    exact lintegral_congr fun x => hf x
  rw [hI, lintegral_congr hc, tr f c 0 1, zero_add, split c 1 (1+c) c1 (by linarith),
    add_comm (1:ℝ) c, e1, split 0 c 1 c0 c1, add_comm]

lemma arccos_anti' (x y : ℝ) (h : x ≤ y) : Real.arccos y ≤ Real.arccos x := by
  simp only [Real.arccos]; linarith [Real.monotone_arcsin h]

lemma inner_eq (a : ℝ) (ha : |a| ≤ 8) :
    {u : ℝ | |a - 9 * Real.cos (Real.pi * u)| ≤ 1} ∩ Set.Icc 0 1
      = Set.Icc (Real.arccos ((a+1)/9) / Real.pi) (Real.arccos ((a-1)/9) / Real.pi) := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_le.mp ha
  ext u
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc, abs_le, div_le_iff₀ hpi,
    le_div_iff₀ hpi]
  constructor
  · rintro ⟨⟨c1, c2⟩, u0, u1⟩
    have hx0 : 0 ≤ u * Real.pi := mul_nonneg u0 hpi.le
    have hx1 : u * Real.pi ≤ Real.pi := by nlinarith
    have e : Real.arccos (Real.cos (Real.pi * u)) = u * Real.pi := by
      rw [mul_comm Real.pi u]; exact Real.arccos_cos hx0 hx1
    rw [← e]
    exact ⟨arccos_anti' _ _ (by linarith), arccos_anti' _ _ (by linarith)⟩
  · rintro ⟨c1, c2⟩
    have hx0 : 0 ≤ u * Real.pi := (Real.arccos_nonneg _).trans c1
    have hx1 : u * Real.pi ≤ Real.pi := c2.trans (Real.arccos_le_pi _)
    have k1 := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hx1 c1
    have k2 := Real.cos_le_cos_of_nonneg_of_le_pi hx0 (Real.arccos_le_pi _) c2
    have m1 : Real.cos (Real.arccos ((a+1)/9)) = (a+1)/9 :=
      Real.cos_arccos (by linarith) (by linarith)
    have m2 : Real.cos (Real.arccos ((a-1)/9)) = (a-1)/9 :=
      Real.cos_arccos (by linarith) (by linarith)
    rw [m1, mul_comm u Real.pi] at k1
    rw [m2, mul_comm u Real.pi] at k2
    refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
    · by_contra hc
      push_neg at hc
      nlinarith
    · by_contra hc
      push_neg at hc
      nlinarith

set_option maxHeartbeats 1000000 in
lemma DD_mono : StrictMonoOn DD (Set.Icc 0 8) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 8) (by unfold DD; fun_prop)
  intro x hx
  rw [interior_Icc] at hx
  obtain ⟨x0, x8⟩ := hx
  have n1 : (x+1)/9 ≠ -1 := by intro h; linarith
  have n2 : (x+1)/9 ≠ 1 := by intro h; linarith
  have n3 : (x-1)/9 ≠ -1 := by intro h; linarith
  have n4 : (x-1)/9 ≠ 1 := by intro h; linarith
  have b1 : HasDerivAt (fun y : ℝ => (y+1)/9) (1/9) x :=
    ((hasDerivAt_id x).add_const 1).div_const 9
  have b2 : HasDerivAt (fun y : ℝ => (y-1)/9) (1/9) x :=
    ((hasDerivAt_id x).sub_const 1).div_const 9
  have a1 : HasDerivAt Real.arcsin (1/Real.sqrt (1-((x+1)/9)^2))
      ((fun y : ℝ => (y+1)/9) x) := Real.hasDerivAt_arcsin n1 n2
  have a2 : HasDerivAt Real.arcsin (1/Real.sqrt (1-((x-1)/9)^2))
      ((fun y : ℝ => (y-1)/9) x) := Real.hasDerivAt_arcsin n3 n4
  have c1 := a1.comp x b1
  have c2 := a2.comp x b2
  have d1 : HasDerivAt (fun x => Real.arcsin ((x+1)/9))
      (1/Real.sqrt (1-((x+1)/9)^2) * (1/9)) x := c1
  have d2 : HasDerivAt (fun x => Real.arcsin ((x-1)/9))
      (1/Real.sqrt (1-((x-1)/9)^2) * (1/9)) x := c2
  have d0 := d1.sub d2
  have d : HasDerivAt DD (1/Real.sqrt (1-((x+1)/9)^2) * (1/9)
      - 1/Real.sqrt (1-((x-1)/9)^2) * (1/9)) x := d0
  rw [d.deriv]
  have p : 0 < Real.sqrt (1-((x+1)/9)^2) := Real.sqrt_pos.mpr (by nlinarith)
  have q : Real.sqrt (1-((x+1)/9)^2) < Real.sqrt (1-((x-1)/9)^2) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have := one_div_lt_one_div_of_lt p q
  linarith

lemma HH_lt (a : ℝ) (ha : |a| ≤ 8) (h0 : a ≠ 0) : HH 0 < HH a := by
  have hH : ∀ x, HH x = DD x / Real.pi := by
    intro x
    simp only [HH, DD, Real.arccos]; ring
  have key : DD 0 < DD |a| := DD_mono ⟨le_rfl, by norm_num⟩ ⟨abs_nonneg a, ha⟩ (abs_pos.mpr h0)
  have ev : DD |a| = DD a := by
    rcases abs_choice a with h | h
    · rw [h]
    · rw [h]
      unfold DD
      rw [show (-a+1)/9 = -((a-1)/9) by ring, show (-a-1)/9 = -((a+1)/9) by ring,
        Real.arcsin_neg, Real.arcsin_neg]
      ring
  rw [ev] at key
  rw [hH, hH]
  exact (div_lt_div_iff_of_pos_right Real.pi_pos).mpr key

lemma HH_cont : Continuous HH := by
  unfold HH
  exact Continuous.div_const (by fun_prop) _

lemma HH_nonneg (a : ℝ) : 0 ≤ HH a := by
  unfold HH
  apply div_nonneg _ Real.pi_pos.le
  linarith [arccos_anti' ((a-1)/9) ((a+1)/9) (by linarith)]

lemma GG_int (r s : ℝ) (h : |r * Real.cos (2 * Real.pi * s)| ≤ 8) :
    ∫⁻ u in Set.Icc (0:ℝ) 1, GG r s u = ENNReal.ofReal (HH (r * Real.cos (2 * Real.pi * s))) := by
  have hS : MeasurableSet {u : ℝ | |r * Real.cos (2 * Real.pi * s) - 9 * Real.cos (Real.pi * u)| ≤ 1} :=
    measurableSet_le (by fun_prop) measurable_const
  have : GG r s = {u : ℝ | |r * Real.cos (2 * Real.pi * s) - 9 * Real.cos (Real.pi * u)| ≤ 1}.indicator 1 := by
    ext u
    simp only [GG, Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
  have hh : ∀ x : ℝ, HH x = Real.arccos ((x-1)/9) / Real.pi - Real.arccos ((x+1)/9) / Real.pi := by
    intro x; unfold HH; ring
  rw [this, lintegral_indicator_one hS, Measure.restrict_apply hS, inner_eq _ h, Real.volume_Icc,
    hh]

lemma cos_bound (r s : ℝ) (hr : |r| ≤ 8) : |r * Real.cos (2 * Real.pi * s)| ≤ 8 := by
  rw [abs_mul]
  calc |r| * |Real.cos (2 * Real.pi * s)| ≤ |r| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
    _ ≤ 8 := by rw [mul_one]; exact hr

set_option maxHeartbeats 2000000 in
lemma vol_T_eq (r : ℝ) (hr : |r| ≤ 8) :
    volume (T r) = ENNReal.ofReal (∫ s in (0:ℝ)..1, HH (r * Real.cos (2 * Real.pi * s))) := by
  have hT : MeasurableSet (T r) := by
    have : T r = (Prod.fst ⁻¹' Set.Icc (0:ℝ) 1) ∩ ((Prod.snd ⁻¹' Set.Icc (0:ℝ) 1) ∩
      {p : ℝ × ℝ | |r * Real.cos (Real.pi * (p.1 + p.2)) - 9 * Real.cos (Real.pi * (p.2 - p.1))| ≤ 1}) := rfl
    rw [this]
    exact (measurable_fst measurableSet_Icc).inter ((measurable_snd measurableSet_Icc).inter
      (measurableSet_le (by fun_prop) measurable_const))
  have h1 : volume (T r) = ∫⁻ s in Set.Icc (0:ℝ) 1, ∫⁻ t in Set.Icc (0:ℝ) 1, FF r s (t - s) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hT, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Set.Icc (0:ℝ) 1
    · rw [Set.indicator_of_mem hs, ← lintegral_indicator measurableSet_Icc,
        ← lintegral_indicator_one (measurable_prodMk_left hT)]
      refine lintegral_congr fun t => ?_
      have e : Real.pi * (2*s+(t-s)) = Real.pi * (s+t) := by ring
      by_cases ht : t ∈ Set.Icc (0:ℝ) 1
      · rw [Set.indicator_of_mem ht]
        unfold FF
        rw [e]
        by_cases hc : |r * Real.cos (Real.pi * (s+t)) - 9 * Real.cos (Real.pi * (t-s))| ≤ 1
        · rw [if_pos hc]
          exact Set.indicator_of_mem (show t ∈ Prod.mk s ⁻¹' T r from ⟨hs, ht, hc⟩) _
        · rw [if_neg hc]
          exact Set.indicator_of_notMem
            (show t ∉ Prod.mk s ⁻¹' T r from fun h => hc h.2.2) _
      · rw [Set.indicator_of_notMem ht]
        exact Set.indicator_of_notMem
          (show t ∉ Prod.mk s ⁻¹' T r from fun h => ht h.2.1) _
    · rw [Set.indicator_of_notMem hs]
      have : Prod.mk s ⁻¹' T r = ∅ := Set.eq_empty_of_forall_notMem fun t h => hs h.1
      rw [this, measure_empty]
  have h2 : ∀ s, ∫⁻ t in Set.Icc (0:ℝ) 1, FF r s (t - s) = ∫⁻ u in Set.Icc (0:ℝ) 1, FF r s u := by
    intro s
    have hper : Function.Periodic (FF r s) 1 := by
      intro u
      have e1 : Real.pi * (2*s+(u+1)) = Real.pi * (2*s+u) + Real.pi := by ring
      have e2 : Real.pi * (u+1) = Real.pi * u + Real.pi := by ring
      unfold FF
      rw [e1, e2, Real.cos_add_pi, Real.cos_add_pi,
        show r * -Real.cos (Real.pi * (2*s+u)) - 9 * -Real.cos (Real.pi * u)
          = -(r * Real.cos (Real.pi * (2*s+u)) - 9 * Real.cos (Real.pi * u)) by ring, abs_neg]
    refine Eq.trans ?_ (per_aux (FF r s) hper (-s))
    refine lintegral_congr fun t => ?_
    rw [sub_eq_add_neg]
  have mF : Measurable (Function.uncurry (FF r)) := by
    unfold Function.uncurry FF
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      measurable_const measurable_const
  have mG : Measurable (Function.uncurry (GG r)) := by
    unfold Function.uncurry GG
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      measurable_const measurable_const
  have h4 : ∀ u, ∫⁻ s in Set.Icc (0:ℝ) 1, FF r s u = ∫⁻ s in Set.Icc (0:ℝ) 1, GG r s u := by
    intro u
    have hper : Function.Periodic (fun s => GG r s u) 1 := by
      intro s
      have e : 2 * Real.pi * (s+1) = 2 * Real.pi * s + 2 * Real.pi := by ring
      simp only [GG]
      rw [e, Real.cos_add_two_pi]
    refine Eq.trans ?_ (per_aux (fun s => GG r s u) hper (u/2))
    refine lintegral_congr fun s => ?_
    have e : Real.pi * (2*s+u) = 2 * Real.pi * (s + u/2) := by ring
    unfold FF GG
    rw [e]
  rw [h1, lintegral_congr h2, lintegral_lintegral_swap mF.aemeasurable, lintegral_congr h4,
    ← lintegral_lintegral_swap mG.aemeasurable,
    lintegral_congr fun s => GG_int r s (cos_bound r s hr)]
  have hc : Continuous (fun s => HH (r * Real.cos (2 * Real.pi * s))) :=
    HH_cont.comp (by fun_prop)
  have hi : IntegrableOn (fun s => HH (r * Real.cos (2 * Real.pi * s))) (Set.Icc (0:ℝ) 1) :=
    hc.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun s => HH_nonneg _),
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

lemma vol_T_strict (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) 8) :
    volume (T 0) < volume (T r) := by
  obtain ⟨r0, r8⟩ := hr
  have hr' : |r| ≤ 8 := by rw [abs_of_pos r0]; exact r8
  rw [vol_T_eq 0 (by norm_num), vol_T_eq r hr']
  refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (intervalIntegral.integral_nonneg zero_le_one
      fun s _ => HH_nonneg (0 * Real.cos (2 * Real.pi * s)))).mpr ?_
  have hc : ∀ r' : ℝ, Continuous (fun s => HH (r' * Real.cos (2 * Real.pi * s))) :=
    fun r' => HH_cont.comp (by fun_prop)
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (hc 0).continuousOn (hc r).continuousOn
  · intro s _
    show HH (0 * Real.cos (2 * Real.pi * s)) ≤ HH (r * Real.cos (2 * Real.pi * s))
    rw [zero_mul]
    by_cases h : r * Real.cos (2 * Real.pi * s) = 0
    · rw [h]
    · exact (HH_lt _ (cos_bound r s hr') h).le
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    show HH (0 * Real.cos (2 * Real.pi * 0)) < HH (r * Real.cos (2 * Real.pi * 0))
    simp only [mul_zero, Real.cos_zero, mul_one]
    exact HH_lt r hr' r0.ne'

theorem putnam_2024_a5
    (IsIntersecting : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Prop)
    (IsIntersecting_def : ∀ r P Q,
      IsIntersecting r P Q ↔ (line[ℝ,P,Q] : Set (EuclideanSpace ℝ (Fin 2)))
      ∩ Metric.sphere ((WithLp.equiv _ _).symm ![r, 0]) 1 ≠ ∅)
    (ProbIntersect : ℝ → ℝ≥0∞)
    (ProbIntersect_def : ∀ r,
      ProbIntersect r = volume {(s, t) : ℝ × ℝ | s ∈ Set.Icc 0 1 ∧ t ∈ Set.Icc 0 1 ∧
        IsIntersecting r
          ((WithLp.equiv _ _).symm ![9 * Real.cos (2 * Real.pi * s), 9 * Real.sin (2 * Real.pi * s)])
          ((WithLp.equiv _ _).symm ![9 * Real.cos (2 * Real.pi * t), 9 * Real.sin (2 * Real.pi * t)]) }) :
    {r | r ∈ Set.Icc 0 8 ∧ ProbIntersect r = ⨅ x ∈ Set.Icc 0 8, ProbIntersect x} =
      putnam_2024_a5_solution := by
  have hP : ∀ r, ProbIntersect r = volume (T r) := by
    intro r
    rw [ProbIntersect_def, ← vol_geom_eq r]
    congr 1
    ext ⟨s, t⟩
    simp only [Set.mem_setOf_eq, IsIntersecting_def, circPt, ctr]
  have hlt : ∀ r ∈ Set.Ioc (0 : ℝ) 8, ProbIntersect 0 < ProbIntersect r := by
    intro r hr
    rw [hP, hP]
    exact vol_T_strict r hr
  have hmin : ProbIntersect 0 = ⨅ x ∈ Set.Icc (0 : ℝ) 8, ProbIntersect x := by
    apply le_antisymm
    · refine le_iInf₂ fun x hx => ?_
      rcases eq_or_lt_of_le hx.1 with h | h
      · rw [← h]
      · exact (hlt x ⟨h, hx.2⟩).le
    · exact iInf₂_le 0 ⟨le_rfl, by norm_num⟩
  ext r
  simp only [Set.mem_setOf_eq, putnam_2024_a5_solution, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hr, hEq⟩
    by_contra hne
    have h0 : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hne)
    have := hlt r ⟨h0, hr.2⟩
    rw [hEq, ← hmin] at this
    exact lt_irrefl _ this
  · rintro rfl
    exact ⟨⟨le_rfl, by norm_num⟩, hmin⟩

#print axioms putnam_2024_a5
