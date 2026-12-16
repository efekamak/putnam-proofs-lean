import Mathlib

/--
Let $r_n$ be the $n$th smallest positive solution to $\tan x = x$ where the argument of tangent is in radians.
Prove that
$$0 < r_{n+1} - r_n - \pi < \frac{1}{(n^2+n)\pi}$$
for $n \geq 1$.
-/
lemma tan_eq_self_unique_in (k : ℕ) (hk : 1 ≤ k) :
    ∃! x : ℝ, x ∈ Set.Ioo ((k:ℝ) * Real.pi) ((k:ℝ) * Real.pi + Real.pi / 2) ∧
      Real.tan x = x := by
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hkp := mul_pos hkpos hpi
  have hmono : StrictMonoOn (fun y : ℝ => Real.tan y - y) (Set.Ioo 0 (Real.pi/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 (Real.pi/2))
    · intro y hy
      have hc : Real.cos y ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1], hy.2⟩).ne'
      exact ((Real.hasDerivAt_tan hc).continuousAt.sub continuousAt_id).continuousWithinAt
    · intro y hy
      rw [interior_Ioo] at hy
      have hcpos : 0 < Real.cos y :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1], hy.2⟩
      have hspos : 0 < Real.sin y :=
        Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2])
      have h := (Real.hasDerivAt_tan hcpos.ne').sub (hasDerivAt_id y)
      have h' : HasDerivAt (fun y => Real.tan y - y) (1 / Real.cos y ^ 2 - 1) y := h
      rw [h'.deriv]
      rw [sub_pos, lt_div_iff₀ (by positivity)]
      nlinarith [Real.sin_sq_add_cos_sq y]
  have hper : ∀ y : ℝ, Real.tan (y + k * Real.pi) = Real.tan y :=
    fun y => (Real.tan_periodic.nat_mul k) y
  have hex : ∃ y ∈ Set.Ioo (0:ℝ) (Real.pi/2), Real.tan y - y = k * Real.pi := by
    obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = 2*(k*Real.pi) + Real.pi + 1 := ⟨_, rfl⟩
    have hDpos : 0 < D := by rw [hDdef]; positivity
    obtain ⟨ε, hεpos, hεD⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * D = 1 :=
      ⟨1/D, by positivity, by field_simp⟩
    have hε1 : ε ≤ 1 := by
      have := mul_pos hεpos (show 0 < D - 1 by rw [hDdef]; nlinarith)
      nlinarith
    have hsin : Real.sin ε ≤ ε := Real.sin_le hεpos.le
    have hcos := Real.one_sub_sq_div_two_le_cos (x := ε)
    have hcpos : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hcos2 : 1/2 ≤ Real.cos ε := by nlinarith
    have htan_pos : 0 < Real.tan ε :=
      Real.tan_pos_of_pos_of_lt_pi_div_two hεpos (by linarith)
    have htle : Real.tan ε ≤ 2*ε := by
      rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcpos]; nlinarith
    obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = (Real.tan ε)⁻¹ := ⟨_, rfl⟩
    have htt : Real.tan ε * t = 1 := by rw [htdef]; exact mul_inv_cancel₀ htan_pos.ne'
    have tpos : 0 < t := by rw [htdef]; exact inv_pos.2 htan_pos
    have h1 : 1 ≤ 2*ε*t := by nlinarith [mul_le_mul_of_nonneg_right htle tpos.le]
    have h2 : D ≤ 2*t := by
      have h3 := mul_le_mul_of_nonneg_right h1 hDpos.le
      have h4 : 2*ε*t*D = 2*t := by
        calc 2*ε*t*D = 2*t*(ε*D) := by ring
          _ = 2*t := by rw [hεD]; ring
      linarith
    have hbpos : 0 < Real.pi/2 - ε := by linarith
    have hcont : ContinuousOn (fun y => Real.tan y - y) (Set.Icc 0 (Real.pi/2 - ε)) := by
      intro y hy
      have hc : Real.cos y ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1], by linarith [hy.2]⟩).ne'
      exact ((Real.hasDerivAt_tan hc).continuousAt.sub continuousAt_id).continuousWithinAt
    have hfb : k * Real.pi ≤ Real.tan (Real.pi/2 - ε) - (Real.pi/2 - ε) := by
      rw [Real.tan_pi_div_two_sub, ← htdef]
      linarith
    obtain ⟨y, hy, hyeq⟩ := intermediate_value_Icc hbpos.le hcont
      ⟨by
        show Real.tan 0 - 0 ≤ k * Real.pi
        rw [Real.tan_zero]; linarith, hfb⟩
    have hyeq' : Real.tan y - y = k * Real.pi := hyeq
    refine ⟨y, ⟨?_, ?_⟩, hyeq'⟩
    · refine lt_of_le_of_ne hy.1 ?_
      intro h
      rw [← h, Real.tan_zero] at hyeq'
      linarith
    · linarith [hy.2]
  obtain ⟨y, hy, hyeq⟩ := hex
  refine ⟨k * Real.pi + y, ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩, ?_⟩
  · rw [add_comm (k * Real.pi) y, hper]; linarith
  · rintro x ⟨⟨h1, h2⟩, h3⟩
    have hy' : x - k * Real.pi ∈ Set.Ioo 0 (Real.pi/2) := ⟨by linarith, by linarith⟩
    have h5 : Real.tan (x - k * Real.pi) = Real.tan x := by
      have := hper (x - k * Real.pi)
      rw [sub_add_cancel] at this
      exact this.symm
    have heq : (fun y => Real.tan y - y) (x - k * Real.pi) = (fun y => Real.tan y - y) y := by
      show Real.tan (x - k * Real.pi) - (x - k * Real.pi) = Real.tan y - y
      rw [h5, h3, hyeq]; ring
    have := hmono.injOn hy' hy heq
    linarith
lemma tan_eq_self_pos_mem (x : ℝ) (hx : 0 < x) (h : Real.tan x = x) :
    ∃ k : ℕ, 1 ≤ k ∧ x ∈ Set.Ioo ((k:ℝ) * Real.pi) ((k:ℝ) * Real.pi + Real.pi / 2) := by
  have hpi := Real.pi_pos
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊x / Real.pi⌋₊ := ⟨_, rfl⟩
  have h1 : (k:ℝ) * Real.pi ≤ x := by
    have := Nat.floor_le (div_nonneg hx.le hpi.le)
    rw [← hk, le_div_iff₀ hpi] at this; exact this
  have h2 : x < ((k:ℝ)+1) * Real.pi := by
    have := Nat.lt_floor_add_one (x / Real.pi)
    rw [← hk, div_lt_iff₀ hpi] at this; exact this
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = x - k * Real.pi := ⟨_, rfl⟩
  have hxt : x = t + k * Real.pi := by linarith
  have ht0 : 0 ≤ t := by linarith
  have htpi : t < Real.pi := by nlinarith
  have htan : Real.tan x = Real.tan t := by
    rw [hxt]
    exact (Real.tan_periodic.nat_mul k) t
  have htx : Real.tan t = x := by rw [← htan]; exact h
  have hlt : t < Real.pi / 2 := by
    by_contra hcon
    push_neg at hcon
    rcases hcon.eq_or_lt with heq | hgt
    · rw [← heq, Real.tan_pi_div_two] at htx
      linarith
    · rw [Real.tan_eq_sin_div_cos] at htx
      have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (by linarith) htpi
      have hc : Real.cos t < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)
      have := div_neg_of_pos_of_neg hs hc
      linarith
  have htpos : 0 < t := by
    rcases ht0.eq_or_lt with heq | hgt
    · rw [← heq, Real.tan_zero] at htx
      linarith
    · exact hgt
  refine ⟨k, ?_, ?_, ?_⟩
  · by_contra hcon
    have hk0 : k = 0 := by omega
    subst hk0
    have hxt0 : x = t := by rw [hxt]; simp
    have := Real.lt_tan htpos hlt
    rw [htx] at this
    linarith
  · linarith
  · linarith
lemma r_mem
    (r : ℕ+ → ℝ)
    (r_def : StrictMono r ∧
      (∀ x ∈ Set.Ioo 0 (r 1), Real.tan x ≠ x) ∧ ∀ n,
        0 < r n ∧
        Real.tan (r n) = r n ∧
        ∀ x, x ∈ Set.Ioo (r n) (r (n + 1)) → Real.tan x ≠ x)
    (n : ℕ+) :
    r n ∈ Set.Ioo (((n:ℕ):ℝ) * Real.pi) (((n:ℕ):ℝ) * Real.pi + Real.pi / 2) := by
  obtain ⟨hmono, hfirst, hr⟩ := r_def
  have hpi := Real.pi_pos
  refine PNat.recOn n ?_ ?_
  · obtain ⟨hpos, htan, -⟩ := hr 1
    obtain ⟨k, hk, hkmem⟩ := tan_eq_self_pos_mem (r 1) hpos htan
    obtain ⟨x, ⟨hxmem, hxtan⟩, -⟩ := tan_eq_self_unique_in 1 le_rfl
    obtain ⟨hx1, hx2⟩ := hxmem
    simp only [Nat.cast_one, one_mul] at hx1 hx2
    have hx0 : 0 < x := by linarith
    have hle : r 1 ≤ x := by
      by_contra h
      push_neg at h
      exact hfirst x ⟨hx0, h⟩ hxtan
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have : (k:ℝ) * Real.pi ≥ Real.pi := by nlinarith
    simp only [PNat.one_coe, Nat.cast_one, one_mul]
    constructor <;> linarith [hkmem.1]
  · intro n ih
    rw [PNat.add_coe, PNat.one_coe]
    push_cast
    obtain ⟨hpos, htan, hno⟩ := hr n
    obtain ⟨hpos', htan', -⟩ := hr (n+1)
    have hn1 : 1 ≤ (n:ℕ) := n.pos
    obtain ⟨k, hk, hkmem⟩ := tan_eq_self_pos_mem (r (n+1)) hpos' htan'
    obtain ⟨x, ⟨hxmem, hxtan⟩, -⟩ := tan_eq_self_unique_in ((n:ℕ)+1) (by omega)
    push_cast at hxmem
    have hlt : r n < r (n+1) := hmono (by rw [← PNat.coe_lt_coe]; simp)
    have hexp : ((n:ℝ) + 1) * Real.pi = (n:ℝ) * Real.pi + Real.pi := by ring
    have hle : r (n+1) ≤ x := by
      by_contra h
      push_neg at h
      exact hno x ⟨by linarith [ih.2, hxmem.1], h⟩ hxtan
    have hk2 : (n:ℕ)+1 ≤ k := by
      by_contra h
      push_neg at h
      have hkn : k ≤ n := by omega
      rcases hkn.lt_or_eq with h1 | h1
      · have h2 : (k:ℝ) + 1 ≤ (n:ℕ) := by exact_mod_cast h1
        nlinarith [ih.1, hkmem.2, hlt, mul_nonneg (sub_nonneg.mpr h2) hpi.le]
      · obtain ⟨y, hy, huniq⟩ := tan_eq_self_unique_in k hk
        have ih' : r n ∈ Set.Ioo ((k:ℝ) * Real.pi) ((k:ℝ) * Real.pi + Real.pi / 2) := by
          rw [h1]; exact ih
        have e1 := huniq (r n) ⟨ih', htan⟩
        have e2 := huniq (r (n+1)) ⟨hkmem, htan'⟩
        linarith
    have hk3 : ((n:ℕ):ℝ) + 1 ≤ k := by exact_mod_cast hk2
    have h4 : (k:ℝ) * Real.pi ≥ (((n:ℕ):ℝ) + 1) * Real.pi := by nlinarith
    constructor
    · linarith [hkmem.1]
    · linarith [hxmem.2]
lemma eq_add_arctan (k : ℕ) (x : ℝ)
    (hx : x ∈ Set.Ioo ((k:ℝ) * Real.pi) ((k:ℝ) * Real.pi + Real.pi / 2))
    (h : Real.tan x = x) :
    x = (k:ℝ) * Real.pi + Real.arctan x := by
  obtain ⟨h1, h2⟩ := hx
  have hp := Real.pi_pos
  have h3 : Real.tan (x - (k:ℝ) * Real.pi) = x := by
    rw [Real.tan_periodic.sub_nat_mul_eq]; exact h
  have h4 : Real.arctan x = x - (k:ℝ) * Real.pi := by
    calc Real.arctan x = Real.arctan (Real.tan (x - (k:ℝ) * Real.pi)) := by rw [h3]
    _ = x - (k:ℝ) * Real.pi := Real.arctan_tan (by linarith) (by linarith)
  linarith
lemma arctan_sub_lt (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    Real.arctan b - Real.arctan a < (b - a) / (1 + a * b) := by
  have h1 : Real.arctan b + Real.arctan (-a)
      = Real.arctan ((b + -a) / (1 - b * (-a))) :=
    Real.arctan_add (by nlinarith)
  have e1 : (b + -a) = b - a := by ring
  have e2 : (1 - b * (-a)) = 1 + a * b := by ring
  rw [e1, e2, Real.arctan_neg] at h1
  have hb : 0 < b := lt_trans ha hab
  have hpos : 0 < (b - a) / (1 + a * b) := by
    apply div_pos
    · linarith
    · nlinarith
  set t := (b - a) / (1 + a * b) with ht
  have hu0 : 0 < Real.arctan t := by
    have := Real.arctan_strictMono hpos
    rwa [Real.arctan_zero] at this
  have hu1 : Real.arctan t < Real.pi / 2 := Real.arctan_lt_pi_div_two t
  have h3 := Real.lt_tan hu0 hu1
  rw [Real.tan_arctan] at h3
  linarith

theorem putnam_2024_b3
    (r : ℕ+ → ℝ)
    (r_def : StrictMono r ∧
      (∀ x ∈ Set.Ioo 0 (r 1), Real.tan x ≠ x) ∧ ∀ n,
        0 < r n ∧
        Real.tan (r n) = r n ∧
        ∀ x, x ∈ Set.Ioo (r n) (r (n + 1)) → Real.tan x ≠ x)
    (n : ℕ+) :
    r (n + 1) - r n - Real.pi ∈ Set.Ioo (0 : ℝ) (1 / ((n ^ 2 + n) * Real.pi)) := by
  have hn : (1:ℝ) ≤ ((n:ℕ):ℝ) := by exact_mod_cast n.pos
  obtain ⟨ha1, ha2⟩ := r_mem r r_def n
  obtain ⟨hb1, hb2⟩ := r_mem r r_def (n+1)
  have hcast : (((n+1:ℕ+):ℕ):ℝ) = ((n:ℕ):ℝ) + 1 := by push_cast; ring
  have hA := eq_add_arctan (n:ℕ) (r n) ⟨ha1, ha2⟩ (r_def.2.2 n).2.1
  have hB := eq_add_arctan ((n+1:ℕ+):ℕ) (r (n+1)) ⟨hb1, hb2⟩ (r_def.2.2 (n+1)).2.1
  rw [hcast] at hb1 hb2 hB
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have ha0 : 0 < r n := by nlinarith
  have hab : r n < r (n+1) := by nlinarith
  have hb0 : 0 < r (n+1) := lt_trans ha0 hab
  have hden : 0 < 1 + r n * r (n+1) := by
    have := mul_pos ha0 hb0
    linarith
  have hδ : r (n+1) - r n - Real.pi = Real.arctan (r (n+1)) - Real.arctan (r n) := by
    linear_combination hB - hA
  have hpos : 0 < Real.arctan (r (n+1)) - Real.arctan (r n) := by
    have := Real.arctan_strictMono hab; linarith
  have hlt := arctan_sub_lt (r n) (r (n+1)) ha0 hab
  have hprod : (((n:ℕ):ℝ) * Real.pi) * ((((n:ℕ):ℝ) + 1) * Real.pi) < r n * r (n+1) :=
    mul_lt_mul'' ha1 hb1 (by positivity) (by positivity)
  have h1 : (Real.arctan (r (n+1)) - Real.arctan (r n)) * (1 + r n * r (n+1))
      < r (n+1) - r n := by
    rwa [lt_div_iff₀ hden] at hlt
  rw [hδ, Set.mem_Ioo]
  refine ⟨hpos, ?_⟩
  push_cast
  rw [lt_div_iff₀ (by positivity)]
  have hm := mul_lt_mul_of_pos_left hprod hpos
  have key : (Real.arctan (r (n+1)) - Real.arctan (r n)) *
      ((((n:ℕ):ℝ) ^ 2 + ((n:ℕ):ℝ)) * Real.pi) * Real.pi < 1 * Real.pi := by
    nlinarith
  exact lt_of_mul_lt_mul_right key hpi.le

#print axioms putnam_2024_b3
