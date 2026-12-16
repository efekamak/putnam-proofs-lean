import Mathlib

open Set

/--
The three vertices of a triangle of sides $a,b,c$ are lattice points and lie on a circle of radius $R$. Show that $abc \geq 2R$.
-/
lemma cross_int (x1 y1 x2 y2 x3 y3 : â„)
    (h1 : x1 = round x1) (h2 : y1 = round y1) (h3 : x2 = round x2)
    (h4 : y2 = round y2) (h5 : x3 = round x3) (h6 : y3 = round y3) :
    âˆƒ n : â„¤, (x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1) = n := by
  refine âŸ¨(round x2 - round x1) * (round y3 - round y1) - (round x3 - round x1) * (round y2 - round y1), ?_âŸ©
  push_cast
  rw [â† h1, â† h2, â† h3, â† h4, â† h5, â† h6]

lemma cross_ne_zero (x1 y1 x2 y2 x3 y3 p q r2 : â„)
    (h1 : (x1 - p)^2 + (y1 - q)^2 = r2)
    (h2 : (x2 - p)^2 + (y2 - q)^2 = r2)
    (h3 : (x3 - p)^2 + (y3 - q)^2 = r2)
    (h12 : Â¬(x1 = x2 âˆ§ y1 = y2)) (h13 : Â¬(x1 = x3 âˆ§ y1 = y3))
    (h23 : Â¬(x2 = x3 âˆ§ y2 = y3)) :
    (x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1) â‰  0 := by
  intro h
  have pos : âˆ€ s t u v : â„, Â¬(s = u âˆ§ t = v) â†’ 0 < (u - s)^2 + (v - t)^2 := by
    intro s t u v hne
    by_contra hc
    push_neg at hc
    apply hne
    have ha : (u - s)^2 = 0 := by nlinarith [sq_nonneg (u - s), sq_nonneg (v - t)]
    have hb : (v - t)^2 = 0 := by nlinarith [sq_nonneg (u - s), sq_nonneg (v - t)]
    have ha' := sq_eq_zero_iff.mp ha
    have hb' := sq_eq_zero_iff.mp hb
    constructor <;> linarith
  have hn := pos x1 y1 x2 y2 h12
  have hm := pos x1 y1 x3 y3 h13
  have e1 : (x3 - x1) * ((x2 - x1)^2 + (y2 - y1)^2)
      = (x2 - x1) * ((x3 - x1)^2 + (y3 - y1)^2) := by
    linear_combination (x3 - x1) * (h2 - h1) - (x2 - x1) * (h3 - h1) + 2 * (y1 - q) * h
  have e2 : (y3 - y1) * ((x2 - x1)^2 + (y2 - y1)^2)
      = (y2 - y1) * ((x3 - x1)^2 + (y3 - y1)^2) := by
    linear_combination (y3 - y1) * (h2 - h1) - (y2 - y1) * (h3 - h1) - 2 * (x1 - p) * h
  generalize hN : (x2 - x1)^2 + (y2 - y1)^2 = n at *
  generalize hM : (x3 - x1)^2 + (y3 - y1)^2 = m at *
  have key : n * m * (m - n) = 0 := by
    linear_combination -((x3 - x1) * n + (x2 - x1) * m) * e1
      - ((y3 - y1) * n + (y2 - y1) * m) * e2 - m^2 * hN + n^2 * hM
  have hmn : m - n = 0 := by
    rcases mul_eq_zero.mp key with h' | h'
    Â· exact absurd h' (mul_pos hn hm).ne'
    Â· exact h'
  have hmn' : m = n := by linarith
  subst hmn'
  have hx := mul_right_cancelâ‚€ hn.ne' e1
  have hy := mul_right_cancelâ‚€ hn.ne' e2
  exact h23 âŸ¨by linarith, by linarithâŸ©

lemma circum_identity (x1 y1 x2 y2 x3 y3 p q r2 : â„)
    (h1 : (x1 - p)^2 + (y1 - q)^2 = r2)
    (h2 : (x2 - p)^2 + (y2 - q)^2 = r2)
    (h3 : (x3 - p)^2 + (y3 - q)^2 = r2) :
    ((x1 - x2)^2 + (y1 - y2)^2) * ((x1 - x3)^2 + (y1 - y3)^2) * ((x2 - x3)^2 + (y2 - y3)^2)
      = 4 * r2 * ((x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1))^2 := by
  obtain âŸ¨d12, hd12âŸ© : âˆƒ d, d = (x1 - p) * (x2 - p) + (y1 - q) * (y2 - q) := âŸ¨_, rflâŸ©
  obtain âŸ¨d13, hd13âŸ© : âˆƒ d, d = (x1 - p) * (x3 - p) + (y1 - q) * (y3 - q) := âŸ¨_, rflâŸ©
  obtain âŸ¨d23, hd23âŸ© : âˆƒ d, d = (x2 - p) * (x3 - p) + (y2 - q) * (y3 - q) := âŸ¨_, rflâŸ©
  have e12 : (x1 - x2)^2 + (y1 - y2)^2 = 2 * r2 - 2 * d12 := by
    subst hd12; linear_combination h1 + h2
  have e13 : (x1 - x3)^2 + (y1 - y3)^2 = 2 * r2 - 2 * d13 := by
    subst hd13; linear_combination h1 + h3
  have e23 : (x2 - x3)^2 + (y2 - y3)^2 = 2 * r2 - 2 * d23 := by
    subst hd23; linear_combination h2 + h3
  have hc : ((x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1))^2
      = 3 * r2^2 - (d12^2 + d13^2 + d23^2)
        + 2 * (d12 * d23 + d23 * d13 + d13 * d12 - r2 * (d12 + d13 + d23)) := by
    subst hd12 hd13 hd23
    linear_combination ((x2 - p)^2 + (y2 - q)^2) * h1 + r2 * h2
      + ((x3 - p)^2 + (y3 - q)^2) * h2 + r2 * h3
      + ((x1 - p)^2 + (y1 - q)^2) * h3 + r2 * h1
      - 2 * ((x1 - p) * (x3 - p) + (y1 - q) * (y3 - q)) * h2
      - 2 * ((x1 - p) * (x2 - p) + (y1 - q) * (y2 - q)) * h3
      - 2 * ((x2 - p) * (x3 - p) + (y2 - q) * (y3 - q)) * h1
  have hG : r2^3 + 2 * d12 * d13 * d23 - r2 * (d12^2 + d13^2 + d23^2) = 0 := by
    subst hd12 hd13 hd23
    linear_combination
      (((x2 - p) * (x3 - p) + (y2 - q) * (y3 - q))^2
        - ((x2 - p)^2 + (y2 - q)^2) * ((x3 - p)^2 + (y3 - q)^2)) * h1
      + (((x1 - p) * (x3 - p) + (y1 - q) * (y3 - q))^2 - r2 * ((x3 - p)^2 + (y3 - q)^2)) * h2
      + (((x1 - p) * (x2 - p) + (y1 - q) * (y2 - q))^2 - r2^2) * h3
  rw [e12, e13, e23, hc]
  linear_combination (-4) * hG

theorem putnam_1971_a3
    (a b c : â„ Ã— â„)
    (R : â„)
    (habclattice : a.1 = round a.1 âˆ§ a.2 = round a.2 âˆ§ b.1 = round b.1 âˆ§ b.2 = round b.2 âˆ§ c.1 = round c.1 âˆ§ c.2 = round c.2)
    (habcneq : a â‰  b âˆ§ a â‰  c âˆ§ b â‰  c)
    (hR : R > 0)
    (hcircle : âˆƒ C : â„ Ã— â„,
      âˆš((a.1 - C.1)^2 + (a.2 - C.2)^2) = R âˆ§
      âˆš((b.1 - C.1)^2 + (b.2 - C.2)^2) = R âˆ§
      âˆš((c.1 - C.1)^2 + (c.2 - C.2)^2) = R) :
    (âˆš((a.1 - b.1)^2 + (a.2 - b.2)^2)) * (âˆš((a.1 - c.1)^2 + (a.2 - c.2)^2)) * (âˆš((b.1 - c.1)^2 + (b.2 - c.2)^2)) â‰¥ 2 * R := by
  obtain âŸ¨ha1, ha2, hb1, hb2, hc1, hc2âŸ© := habclattice
  obtain âŸ¨hab, hac, hbcâŸ© := habcneq
  obtain âŸ¨C, hA, hB, hCâŸ© := hcircle
  have sq_of : âˆ€ x : â„, 0 â‰¤ x â†’ âˆšx = R â†’ x = R^2 := by
    intro x hx h
    rw [â† h, Real.sq_sqrt hx]
  have h1 := sq_of _ (by positivity) hA
  have h2 := sq_of _ (by positivity) hB
  have h3 := sq_of _ (by positivity) hC
  obtain âŸ¨D, hDdefâŸ© : âˆƒ D : â„,
      D = (b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2) := âŸ¨_, rflâŸ©
  obtain âŸ¨n, hnâŸ© := cross_int a.1 a.2 b.1 b.2 c.1 c.2 ha1 ha2 hb1 hb2 hc1 hc2
  have hD : D â‰  0 := by
    rw [hDdef]
    exact cross_ne_zero a.1 a.2 b.1 b.2 c.1 c.2 C.1 C.2 (R^2) h1 h2 h3
      (fun h => hab (Prod.ext h.1 h.2)) (fun h => hac (Prod.ext h.1 h.2))
      (fun h => hbc (Prod.ext h.1 h.2))
  have hDn : D = (n : â„) := by rw [hDdef, hn]
  have hn0 : n â‰  0 := by
    intro h
    apply hD
    rw [hDn, h]
    simp
  have hD1 : 1 â‰¤ |D| := by
    rw [hDn]
    have := Int.one_le_abs hn0
    rw [â† Int.cast_abs]
    exact_mod_cast this
  have hX : 0 â‰¤ (a.1 - b.1)^2 + (a.2 - b.2)^2 := by positivity
  have hY : 0 â‰¤ (a.1 - c.1)^2 + (a.2 - c.2)^2 := by positivity
  have key : âˆš((a.1 - b.1)^2 + (a.2 - b.2)^2) * âˆš((a.1 - c.1)^2 + (a.2 - c.2)^2)
      * âˆš((b.1 - c.1)^2 + (b.2 - c.2)^2)
      = âˆš(((a.1 - b.1)^2 + (a.2 - b.2)^2) * ((a.1 - c.1)^2 + (a.2 - c.2)^2)
          * ((b.1 - c.1)^2 + (b.2 - c.2)^2)) := by
    rw [Real.sqrt_mul (mul_nonneg hX hY), Real.sqrt_mul hX]
  rw [key, circum_identity a.1 a.2 b.1 b.2 c.1 c.2 C.1 C.2 (R^2) h1 h2 h3, â† hDdef]
  have hs : âˆš(4 * R^2 * D^2) = 2 * R * |D| := by
    rw [show 4 * R^2 * D^2 = (2 * R * |D|)^2 by rw [mul_pow, mul_pow, sq_abs]; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hs]
  nlinarith

#print axioms putnam_1971_a3
