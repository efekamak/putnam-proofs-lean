import Mathlib

open Polynomial

-- Note: boosts domain of "isred" to all reals instead of just positive reals
-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2022_b3_solution : Prop := True
/--
Assign to each positive real number a color, either red or blue. Let $D$ be the set of all distances $d>0$ such that there are two points of the same color at distance $d$ apart. Recolor the positive reals so that the numbers in $D$ are red and the numbers not in $D$ are blue. If we iterate this recoloring process, will we always end up with all the numbers red after a finite number of steps?
-/
lemma alt_of_not_recolor
    (recolor : (â„ â†’ Prop) â†’ (â„ â†’ Prop))
    (hrecolor : âˆ€ isred d, recolor isred d â†” âˆƒ p q : â„, p > 0 âˆ§ q > 0 âˆ§ p < q âˆ§ isred p = isred q âˆ§ q - p = d)
    (c : â„ â†’ Prop) (e : â„) (he : 0 < e) (h : Â¬ recolor c e) :
    âˆ€ p > 0, Â¬ (c p â†” c (p + e)) := by
  intro p hp hiff
  apply h
  rw [hrecolor]
  exact âŸ¨p, p + e, hp, by linarith, by linarith, propext hiff, by ringâŸ©

lemma recolor_add
    (recolor : (â„ â†’ Prop) â†’ (â„ â†’ Prop))
    (hrecolor : âˆ€ isred d, recolor isred d â†” âˆƒ p q : â„, p > 0 âˆ§ q > 0 âˆ§ p < q âˆ§ isred p = isred q âˆ§ q - p = d)
    (c : â„ â†’ Prop) (e f : â„) (he : 0 < e) (hf : 0 < f)
    (h1 : Â¬ recolor c e) (h2 : Â¬ recolor c f) : recolor c (e + f) := by
  have key : âˆ€ g : â„, 0 < g â†’ Â¬ recolor c g â†’ âˆ€ p : â„, p > 0 â†’ Â¬ (c p â†” c (p + g)) := by
    intro g hg h p hp hiff
    apply h
    rw [hrecolor]
    exact âŸ¨p, p + g, hp, by linarith, by linarith, propext hiff, by ringâŸ©
  rw [hrecolor]
  refine âŸ¨1, 1 + e + f, by norm_num, by linarith, by linarith, ?_, by ringâŸ©
  apply propext
  have a := key e he h1 1 one_pos
  have b := key f hf h2 (1 + e) (by linarith)
  tauto

lemma not_recolor_three
    (recolor : (â„ â†’ Prop) â†’ (â„ â†’ Prop))
    (hrecolor : âˆ€ isred d, recolor isred d â†” âˆƒ p q : â„, p > 0 âˆ§ q > 0 âˆ§ p < q âˆ§ isred p = isred q âˆ§ q - p = d)
    (c : â„ â†’ Prop) (e : â„) (he : 0 < e) (h : Â¬ recolor c e) : Â¬ recolor c (3 * e) := by
  intro hr
  rw [hrecolor] at hr
  obtain âŸ¨p, q, hp, hq, hpq, hc, hdâŸ© := hr
  have h1 := alt_of_not_recolor recolor hrecolor c e he h
  have hq' : q = p + e + e + e := by linarith
  have a := h1 p hp
  have b := h1 (p + e) (by linarith)
  have d := h1 (p + e + e) (by linarith)
  have this : c p â†” c q := Iff.of_eq hc
  rw [hq'] at this
  tauto

lemma periodic_of_alt (D : â„ â†’ Prop) (d : â„) (hd : 0 < d)
    (halt : âˆ€ p > 0, Â¬ (D p â†” D (p + d))) :
    âˆ€ p > 0, (D p â†” D (p + 2 * d)) := by
  intro p hp
  have h1 := halt p hp
  have h2 := halt (p + d) (by linarith)
  have h3 : p + d + d = p + 2 * d := by ring
  rw [h3] at h2
  tauto

lemma key (D : â„ â†’ Prop)
    (hadd : âˆ€ e f : â„, 0 < e â†’ 0 < f â†’ Â¬ D e â†’ Â¬ D f â†’ D (e + f))
    (htri : âˆ€ e : â„, 0 < e â†’ Â¬ D e â†’ Â¬ D (3 * e))
    (d : â„) (hd : 0 < d) (halt : âˆ€ p > 0, Â¬ (D p â†” D (p + d))) : False := by
  have hA : âˆ€ p > 0, D p â†’ Â¬ D (p + d) := fun p hp h1 h2 =>
    halt p hp âŸ¨fun _ => h2, fun _ => h1âŸ©
  have hB : âˆ€ p > 0, Â¬ D p â†’ D (p + d) := fun p hp h1 => by
    by_contra h2
    exact halt p hp âŸ¨fun h => absurd h h1, fun h => absurd h h2âŸ©
  by_cases h : D d
  Â· have n2 : Â¬ D (d + d) := hA d hd h
    have a3 : D (d + d + d) := hB (d + d) (by linarith) n2
    have n4 : Â¬ D (d + d + d + d) := hA _ (by linarith) a3
    have h6 := hadd (d + d) (d + d + d + d) (by linarith) (by linarith) n2 n4
    have h7 := htri (d + d) (by linarith) n2
    have : 3 * (d + d) = (d + d) + (d + d + d + d) := by ring
    rw [this] at h7
    exact h7 h6
  Â· have hD : D (d / 2) := by
      by_contra hh
      have h1 := htri (d / 2) (by linarith) hh
      have h2 := hB (d / 2) (by linarith) hh
      have : 3 * (d / 2) = d / 2 + d := by ring
      rw [this] at h1
      exact h1 h2
    have a1 : Â¬ D (d / 2 + d) := hA (d / 2) (by linarith) hD
    have a2 : D (d / 2 + d + d) := hB _ (by linarith) a1
    have a3 : Â¬ D (d / 2 + d + d + d) := hA _ (by linarith) a2
    have a4 : D (d / 2 + d + d + d + d) := hB _ (by linarith) a3
    have h7 := htri (d / 2 + d) (by linarith) a1
    have : 3 * (d / 2 + d) = d / 2 + d + d + d + d := by ring
    rw [this] at h7
    exact h7 a4

theorem putnam_2022_b3
  (recolor : (â„ â†’ Prop) â†’ (â„ â†’ Prop))
  (hrecolor : âˆ€ isred d, recolor isred d â†” âˆƒ p q : â„, p > 0 âˆ§ q > 0 âˆ§ p < q âˆ§ isred p = isred q âˆ§ q - p = d) :
  (âˆ€ isred, (âˆƒ k, âˆ€ p > 0, (recolor^[k] isred) p)) â†” putnam_2022_b3_solution := by
  refine âŸ¨fun _ => trivial, fun _ isred => âŸ¨2, fun p hp => ?_âŸ©âŸ©
  show recolor (recolor isred) p
  by_contra h
  exact key (recolor isred)
    (fun e f he hf h1 h2 => recolor_add recolor hrecolor isred e f he hf h1 h2)
    (fun e he h1 => not_recolor_three recolor hrecolor isred e he h1)
    p hp
    (alt_of_not_recolor recolor hrecolor (recolor isred) p hp h)

#print axioms putnam_2022_b3
