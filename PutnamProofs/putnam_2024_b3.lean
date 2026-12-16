import Mathlib

/--
Let $r_n$ be the $n$th smallest positive solution to $\tan x = x$ where the argument of tangent is in radians.
Prove that
$$0 < r_{n+1} - r_n - \pi < \frac{1}{(n^2+n)\pi}$$
for $n \geq 1$.
-/
lemma tan_eq_self_unique_in (k : â„•) (hk : 1 â‰¤ k) :
    âˆƒ! x : â„, x âˆˆ Set.Ioo ((k:â„) * Real.pi) ((k:â„) * Real.pi + Real.pi / 2) âˆ§
      Real.tan x = x := by
  have hkpos : (0:â„) < k := by exact_mod_cast hk
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hkp := mul_pos hkpos hpi
  have hmono : StrictMonoOn (fun y : â„ => Real.tan y - y) (Set.Ioo 0 (Real.pi/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 (Real.pi/2))
    Â· intro y hy
      have hc : Real.cos y â‰  0 :=
        (Real.cos_pos_of_mem_Ioo âŸ¨by linarith [hy.1], hy.2âŸ©).ne'
      exact ((Real.hasDerivAt_tan hc).continuousAt.sub continuousAt_id).continuousWithinAt
    Â· intro y hy
      rw [interior_Ioo] at hy
      have hcpos : 0 < Real.cos y :=
        Real.cos_pos_of_mem_Ioo âŸ¨by linarith [hy.1], hy.2âŸ©
      have hspos : 0 < Real.sin y :=
        Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2])
      have h := (Real.hasDerivAt_tan hcpos.ne').sub (hasDerivAt_id y)
      have h' : HasDerivAt (fun y => Real.tan y - y) (1 / Real.cos y ^ 2 - 1) y := h
      rw [h'.deriv]
      rw [sub_pos, lt_div_iffâ‚€ (by positivity)]
      nlinarith [Real.sin_sq_add_cos_sq y]
  have hper : âˆ€ y : â„, Real.tan (y + k * Real.pi) = Real.tan y :=
    fun y => (Real.tan_periodic.nat_mul k) y
  have hex : âˆƒ y âˆˆ Set.Ioo (0:â„) (Real.pi/2), Real.tan y - y = k * Real.pi := by
    obtain âŸ¨D, hDdefâŸ© : âˆƒ D : â„, D = 2*(k*Real.pi) + Real.pi + 1 := âŸ¨_, rflâŸ©
    have hDpos : 0 < D := by rw [hDdef]; positivity
    obtain âŸ¨Îµ, hÎµpos, hÎµDâŸ© : âˆƒ Îµ : â„, 0 < Îµ âˆ§ Îµ * D = 1 :=
      âŸ¨1/D, by positivity, by field_simpâŸ©
    have hÎµ1 : Îµ â‰¤ 1 := by
      have := mul_pos hÎµpos (show 0 < D - 1 by rw [hDdef]; nlinarith)
      nlinarith
    have hsin : Real.sin Îµ â‰¤ Îµ := Real.sin_le hÎµpos.le
    have hcos := Real.one_sub_sq_div_two_le_cos (x := Îµ)
    have hcpos : 0 < Real.cos Îµ := Real.cos_pos_of_mem_Ioo âŸ¨by linarith, by linarithâŸ©
    have hcos2 : 1/2 â‰¤ Real.cos Îµ := by nlinarith
    have htan_pos : 0 < Real.tan Îµ :=
      Real.tan_pos_of_pos_of_lt_pi_div_two hÎµpos (by linarith)
    have htle : Real.tan Îµ â‰¤ 2*Îµ := by
      rw [Real.tan_eq_sin_div_cos, div_le_iffâ‚€ hcpos]; nlinarith
    obtain âŸ¨t, htdefâŸ© : âˆƒ t : â„, t = (Real.tan Îµ)â»Â¹ := âŸ¨_, rflâŸ©
    have htt : Real.tan Îµ * t = 1 := by rw [htdef]; exact mul_inv_cancelâ‚€ htan_pos.ne'
    have tpos : 0 < t := by rw [htdef]; exact inv_pos.2 htan_pos
    have h1 : 1 â‰¤ 2*Îµ*t := by nlinarith [mul_le_mul_of_nonneg_right htle tpos.le]
    have h2 : D â‰¤ 2*t := by
      have h3 := mul_le_mul_of_nonneg_right h1 hDpos.le
      have h4 : 2*Îµ*t*D = 2*t := by
        calc 2*Îµ*t*D = 2*t*(Îµ*D) := by ring
          _ = 2*t := by rw [hÎµD]; ring
      linarith
    have hbpos : 0 < Real.pi/2 - Îµ := by linarith
    have hcont : ContinuousOn (fun y => Real.tan y - y) (Set.Icc 0 (Real.pi/2 - Îµ)) := by
      intro y hy
      have hc : Real.cos y â‰  0 :=
        (Real.cos_pos_of_mem_Ioo âŸ¨by linarith [hy.1], by linarith [hy.2]âŸ©).ne'
      exact ((Real.hasDerivAt_tan hc).continuousAt.sub continuousAt_id).continuousWithinAt
    have hfb : k * Real.pi â‰¤ Real.tan (Real.pi/2 - Îµ) - (Real.pi/2 - Îµ) := by
      rw [Real.tan_pi_div_two_sub, â† htdef]
      linarith
    obtain âŸ¨y, hy, hyeqâŸ© := intermediate_value_Icc hbpos.le hcont
      âŸ¨by
        show Real.tan 0 - 0 â‰¤ k * Real.pi
        rw [Real.tan_zero]; linarith, hfbâŸ©
    have hyeq' : Real.tan y - y = k * Real.pi := hyeq
    refine âŸ¨y, âŸ¨?_, ?_âŸ©, hyeq'âŸ©
    Â· refine lt_of_le_of_ne hy.1 ?_
      intro h
      rw [â† h, Real.tan_zero] at hyeq'
      linarith
    Â· linarith [hy.2]
  obtain âŸ¨y, hy, hyeqâŸ© := hex
  refine âŸ¨k * Real.pi + y, âŸ¨âŸ¨by linarith [hy.1], by linarith [hy.2]âŸ©, ?_âŸ©, ?_âŸ©
  Â· rw [add_comm (k * Real.pi) y, hper]; linarith
  Â· rintro x âŸ¨âŸ¨h1, h2âŸ©, h3âŸ©
    have hy' : x - k * Real.pi âˆˆ Set.Ioo 0 (Real.pi/2) := âŸ¨by linarith, by linarithâŸ©
    have h5 : Real.tan (x - k * Real.pi) = Real.tan x := by
      have := hper (x - k * Real.pi)
      rw [sub_add_cancel] at this
      exact this.symm
    have heq : (fun y => Real.tan y - y) (x - k * Real.pi) = (fun y => Real.tan y - y) y := by
      show Real.tan (x - k * Real.pi) - (x - k * Real.pi) = Real.tan y - y
      rw [h5, h3, hyeq]; ring
    have := hmono.injOn hy' hy heq
    linarith
lemma tan_eq_self_pos_mem (x : â„) (hx : 0 < x) (h : Real.tan x = x) :
    âˆƒ k : â„•, 1 â‰¤ k âˆ§ x âˆˆ Set.Ioo ((k:â„) * Real.pi) ((k:â„) * Real.pi + Real.pi / 2) := by
  have hpi := Real.pi_pos
  obtain âŸ¨k, hkâŸ© : âˆƒ k : â„•, k = âŒŠx / Real.piâŒ‹â‚Š := âŸ¨_, rflâŸ©
  have h1 : (k:â„) * Real.pi â‰¤ x := by
    have := Nat.floor_le (div_nonneg hx.le hpi.le)
    rw [â† hk, le_div_iffâ‚€ hpi] at this; exact this
  have h2 : x < ((k:â„)+1) * Real.pi := by
    have := Nat.lt_floor_add_one (x / Real.pi)
    rw [â† hk, div_lt_iffâ‚€ hpi] at this; exact this
  obtain âŸ¨t, htâŸ© : âˆƒ t : â„, t = x - k * Real.pi := âŸ¨_, rflâŸ©
  have hxt : x = t + k * Real.pi := by linarith
  have ht0 : 0 â‰¤ t := by linarith
  have htpi : t < Real.pi := by nlinarith
  have htan : Real.tan x = Real.tan t := by
    rw [hxt]
    exact (Real.tan_periodic.nat_mul k) t
  have htx : Real.tan t = x := by rw [â† htan]; exact h
  have hlt : t < Real.pi / 2 := by
    by_contra hcon
    push_neg at hcon
    rcases hcon.eq_or_lt with heq | hgt
    Â· rw [â† heq, Real.tan_pi_div_two] at htx
      linarith
    Â· rw [Real.tan_eq_sin_div_cos] at htx
      have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (by linarith) htpi
      have hc : Real.cos t < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)
      have := div_neg_of_pos_of_neg hs hc
      linarith
  have htpos : 0 < t := by
    rcases ht0.eq_or_lt with heq | hgt
    Â· rw [â† heq, Real.tan_zero] at htx
      linarith
    Â· exact hgt
  refine âŸ¨k, ?_, ?_, ?_âŸ©
  Â· by_contra hcon
    have hk0 : k = 0 := by omega
    subst hk0
    have hxt0 : x = t := by rw [hxt]; simp
    have := Real.lt_tan htpos hlt
    rw [htx] at this
    linarith
  Â· linarith
  Â· linarith
lemma r_mem
    (r : â„•+ â†’ â„)
    (r_def : StrictMono r âˆ§
      (âˆ€ x âˆˆ Set.Ioo 0 (r 1), Real.tan x â‰  x) âˆ§ âˆ€ n,
        0 < r n âˆ§
        Real.tan (r n) = r n âˆ§
        âˆ€ x, x âˆˆ Set.Ioo (r n) (r (n + 1)) â†’ Real.tan x â‰  x)
    (n : â„•+) :
    r n âˆˆ Set.Ioo (((n:â„•):â„) * Real.pi) (((n:â„•):â„) * Real.pi + Real.pi / 2) := by
  obtain âŸ¨hmono, hfirst, hrâŸ© := r_def
  have hpi := Real.pi_pos
  refine PNat.recOn n ?_ ?_
  Â· obtain âŸ¨hpos, htan, -âŸ© := hr 1
    obtain âŸ¨k, hk, hkmemâŸ© := tan_eq_self_pos_mem (r 1) hpos htan
    obtain âŸ¨x, âŸ¨hxmem, hxtanâŸ©, -âŸ© := tan_eq_self_unique_in 1 le_rfl
    obtain âŸ¨hx1, hx2âŸ© := hxmem
    simp only [Nat.cast_one, one_mul] at hx1 hx2
    have hx0 : 0 < x := by linarith
    have hle : r 1 â‰¤ x := by
      by_contra h
      push_neg at h
      exact hfirst x âŸ¨hx0, hâŸ© hxtan
    have hk' : (1:â„) â‰¤ k := by exact_mod_cast hk
    have : (k:â„) * Real.pi â‰¥ Real.pi := by nlinarith
    simp only [PNat.one_coe, Nat.cast_one, one_mul]
    constructor <;> linarith [hkmem.1]
  Â· intro n ih
    rw [PNat.add_coe, PNat.one_coe]
    push_cast
    obtain âŸ¨hpos, htan, hnoâŸ© := hr n
    obtain âŸ¨hpos', htan', -âŸ© := hr (n+1)
    have hn1 : 1 â‰¤ (n:â„•) := n.pos
    obtain âŸ¨k, hk, hkmemâŸ© := tan_eq_self_pos_mem (r (n+1)) hpos' htan'
    obtain âŸ¨x, âŸ¨hxmem, hxtanâŸ©, -âŸ© := tan_eq_self_unique_in ((n:â„•)+1) (by omega)
    push_cast at hxmem
    have hlt : r n < r (n+1) := hmono (by rw [â† PNat.coe_lt_coe]; simp)
    have hexp : ((n:â„) + 1) * Real.pi = (n:â„) * Real.pi + Real.pi := by ring
    have hle : r (n+1) â‰¤ x := by
      by_contra h
      push_neg at h
      exact hno x âŸ¨by linarith [ih.2, hxmem.1], hâŸ© hxtan
    have hk2 : (n:â„•)+1 â‰¤ k := by
      by_contra h
      push_neg at h
      have hkn : k â‰¤ n := by omega
      rcases hkn.lt_or_eq with h1 | h1
      Â· have h2 : (k:â„) + 1 â‰¤ (n:â„•) := by exact_mod_cast h1
        nlinarith [ih.1, hkmem.2, hlt, mul_nonneg (sub_nonneg.mpr h2) hpi.le]
      Â· obtain âŸ¨y, hy, huniqâŸ© := tan_eq_self_unique_in k hk
        have ih' : r n âˆˆ Set.Ioo ((k:â„) * Real.pi) ((k:â„) * Real.pi + Real.pi / 2) := by
          rw [h1]; exact ih
        have e1 := huniq (r n) âŸ¨ih', htanâŸ©
        have e2 := huniq (r (n+1)) âŸ¨hkmem, htan'âŸ©
        linarith
    have hk3 : ((n:â„•):â„) + 1 â‰¤ k := by exact_mod_cast hk2
    have h4 : (k:â„) * Real.pi â‰¥ (((n:â„•):â„) + 1) * Real.pi := by nlinarith
    constructor
    Â· linarith [hkmem.1]
    Â· linarith [hxmem.2]
lemma eq_add_arctan (k : â„•) (x : â„)
    (hx : x âˆˆ Set.Ioo ((k:â„) * Real.pi) ((k:â„) * Real.pi + Real.pi / 2))
    (h : Real.tan x = x) :
    x = (k:â„) * Real.pi + Real.arctan x := by
  obtain âŸ¨h1, h2âŸ© := hx
  have hp := Real.pi_pos
  have h3 : Real.tan (x - (k:â„) * Real.pi) = x := by
    rw [Real.tan_periodic.sub_nat_mul_eq]; exact h
  have h4 : Real.arctan x = x - (k:â„) * Real.pi := by
    calc Real.arctan x = Real.arctan (Real.tan (x - (k:â„) * Real.pi)) := by rw [h3]
    _ = x - (k:â„) * Real.pi := Real.arctan_tan (by linarith) (by linarith)
  linarith
lemma arctan_sub_lt (a b : â„) (ha : 0 < a) (hab : a < b) :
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
    Â· linarith
    Â· nlinarith
  set t := (b - a) / (1 + a * b) with ht
  have hu0 : 0 < Real.arctan t := by
    have := Real.arctan_strictMono hpos
    rwa [Real.arctan_zero] at this
  have hu1 : Real.arctan t < Real.pi / 2 := Real.arctan_lt_pi_div_two t
  have h3 := Real.lt_tan hu0 hu1
  rw [Real.tan_arctan] at h3
  linarith

theorem putnam_2024_b3
    (r : â„•+ â†’ â„)
    (r_def : StrictMono r âˆ§
      (âˆ€ x âˆˆ Set.Ioo 0 (r 1), Real.tan x â‰  x) âˆ§ âˆ€ n,
        0 < r n âˆ§
        Real.tan (r n) = r n âˆ§
        âˆ€ x, x âˆˆ Set.Ioo (r n) (r (n + 1)) â†’ Real.tan x â‰  x)
    (n : â„•+) :
    r (n + 1) - r n - Real.pi âˆˆ Set.Ioo (0 : â„) (1 / ((n ^ 2 + n) * Real.pi)) := by
  have hn : (1:â„) â‰¤ ((n:â„•):â„) := by exact_mod_cast n.pos
  obtain âŸ¨ha1, ha2âŸ© := r_mem r r_def n
  obtain âŸ¨hb1, hb2âŸ© := r_mem r r_def (n+1)
  have hcast : (((n+1:â„•+):â„•):â„) = ((n:â„•):â„) + 1 := by push_cast; ring
  have hA := eq_add_arctan (n:â„•) (r n) âŸ¨ha1, ha2âŸ© (r_def.2.2 n).2.1
  have hB := eq_add_arctan ((n+1:â„•+):â„•) (r (n+1)) âŸ¨hb1, hb2âŸ© (r_def.2.2 (n+1)).2.1
  rw [hcast] at hb1 hb2 hB
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have ha0 : 0 < r n := by nlinarith
  have hab : r n < r (n+1) := by nlinarith
  have hb0 : 0 < r (n+1) := lt_trans ha0 hab
  have hden : 0 < 1 + r n * r (n+1) := by
    have := mul_pos ha0 hb0
    linarith
  have hÎ´ : r (n+1) - r n - Real.pi = Real.arctan (r (n+1)) - Real.arctan (r n) := by
    linear_combination hB - hA
  have hpos : 0 < Real.arctan (r (n+1)) - Real.arctan (r n) := by
    have := Real.arctan_strictMono hab; linarith
  have hlt := arctan_sub_lt (r n) (r (n+1)) ha0 hab
  have hprod : (((n:â„•):â„) * Real.pi) * ((((n:â„•):â„) + 1) * Real.pi) < r n * r (n+1) :=
    mul_lt_mul'' ha1 hb1 (by positivity) (by positivity)
  have h1 : (Real.arctan (r (n+1)) - Real.arctan (r n)) * (1 + r n * r (n+1))
      < r (n+1) - r n := by
    rwa [lt_div_iffâ‚€ hden] at hlt
  rw [hÎ´, Set.mem_Ioo]
  refine âŸ¨hpos, ?_âŸ©
  push_cast
  rw [lt_div_iffâ‚€ (by positivity)]
  have hm := mul_lt_mul_of_pos_left hprod hpos
  have key : (Real.arctan (r (n+1)) - Real.arctan (r n)) *
      ((((n:â„•):â„) ^ 2 + ((n:â„•):â„)) * Real.pi) * Real.pi < 1 * Real.pi := by
    nlinarith
  exact lt_of_mul_lt_mul_right key hpi.le

#print axioms putnam_2024_b3
