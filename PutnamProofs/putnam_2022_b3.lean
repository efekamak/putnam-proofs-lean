import Mathlib

open Polynomial

-- Note: boosts domain of "isred" to all reals instead of just positive reals
-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2022_b3_solution : Prop := True
/--
Assign to each positive real number a color, either red or blue. Let $D$ be the set of all distances $d>0$ such that there are two points of the same color at distance $d$ apart. Recolor the positive reals so that the numbers in $D$ are red and the numbers not in $D$ are blue. If we iterate this recoloring process, will we always end up with all the numbers red after a finite number of steps?
-/
lemma alt_of_not_recolor
    (recolor : (ℝ → Prop) → (ℝ → Prop))
    (hrecolor : ∀ isred d, recolor isred d ↔ ∃ p q : ℝ, p > 0 ∧ q > 0 ∧ p < q ∧ isred p = isred q ∧ q - p = d)
    (c : ℝ → Prop) (e : ℝ) (he : 0 < e) (h : ¬ recolor c e) :
    ∀ p > 0, ¬ (c p ↔ c (p + e)) := by
  intro p hp hiff
  apply h
  rw [hrecolor]
  exact ⟨p, p + e, hp, by linarith, by linarith, propext hiff, by ring⟩

lemma recolor_add
    (recolor : (ℝ → Prop) → (ℝ → Prop))
    (hrecolor : ∀ isred d, recolor isred d ↔ ∃ p q : ℝ, p > 0 ∧ q > 0 ∧ p < q ∧ isred p = isred q ∧ q - p = d)
    (c : ℝ → Prop) (e f : ℝ) (he : 0 < e) (hf : 0 < f)
    (h1 : ¬ recolor c e) (h2 : ¬ recolor c f) : recolor c (e + f) := by
  have key : ∀ g : ℝ, 0 < g → ¬ recolor c g → ∀ p : ℝ, p > 0 → ¬ (c p ↔ c (p + g)) := by
    intro g hg h p hp hiff
    apply h
    rw [hrecolor]
    exact ⟨p, p + g, hp, by linarith, by linarith, propext hiff, by ring⟩
  rw [hrecolor]
  refine ⟨1, 1 + e + f, by norm_num, by linarith, by linarith, ?_, by ring⟩
  apply propext
  have a := key e he h1 1 one_pos
  have b := key f hf h2 (1 + e) (by linarith)
  tauto

lemma not_recolor_three
    (recolor : (ℝ → Prop) → (ℝ → Prop))
    (hrecolor : ∀ isred d, recolor isred d ↔ ∃ p q : ℝ, p > 0 ∧ q > 0 ∧ p < q ∧ isred p = isred q ∧ q - p = d)
    (c : ℝ → Prop) (e : ℝ) (he : 0 < e) (h : ¬ recolor c e) : ¬ recolor c (3 * e) := by
  intro hr
  rw [hrecolor] at hr
  obtain ⟨p, q, hp, hq, hpq, hc, hd⟩ := hr
  have h1 := alt_of_not_recolor recolor hrecolor c e he h
  have hq' : q = p + e + e + e := by linarith
  have a := h1 p hp
  have b := h1 (p + e) (by linarith)
  have d := h1 (p + e + e) (by linarith)
  have this : c p ↔ c q := Iff.of_eq hc
  rw [hq'] at this
  tauto

lemma periodic_of_alt (D : ℝ → Prop) (d : ℝ) (hd : 0 < d)
    (halt : ∀ p > 0, ¬ (D p ↔ D (p + d))) :
    ∀ p > 0, (D p ↔ D (p + 2 * d)) := by
  intro p hp
  have h1 := halt p hp
  have h2 := halt (p + d) (by linarith)
  have h3 : p + d + d = p + 2 * d := by ring
  rw [h3] at h2
  tauto

lemma key (D : ℝ → Prop)
    (hadd : ∀ e f : ℝ, 0 < e → 0 < f → ¬ D e → ¬ D f → D (e + f))
    (htri : ∀ e : ℝ, 0 < e → ¬ D e → ¬ D (3 * e))
    (d : ℝ) (hd : 0 < d) (halt : ∀ p > 0, ¬ (D p ↔ D (p + d))) : False := by
  have hA : ∀ p > 0, D p → ¬ D (p + d) := fun p hp h1 h2 =>
    halt p hp ⟨fun _ => h2, fun _ => h1⟩
  have hB : ∀ p > 0, ¬ D p → D (p + d) := fun p hp h1 => by
    by_contra h2
    exact halt p hp ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  by_cases h : D d
  · have n2 : ¬ D (d + d) := hA d hd h
    have a3 : D (d + d + d) := hB (d + d) (by linarith) n2
    have n4 : ¬ D (d + d + d + d) := hA _ (by linarith) a3
    have h6 := hadd (d + d) (d + d + d + d) (by linarith) (by linarith) n2 n4
    have h7 := htri (d + d) (by linarith) n2
    have : 3 * (d + d) = (d + d) + (d + d + d + d) := by ring
    rw [this] at h7
    exact h7 h6
  · have hD : D (d / 2) := by
      by_contra hh
      have h1 := htri (d / 2) (by linarith) hh
      have h2 := hB (d / 2) (by linarith) hh
      have : 3 * (d / 2) = d / 2 + d := by ring
      rw [this] at h1
      exact h1 h2
    have a1 : ¬ D (d / 2 + d) := hA (d / 2) (by linarith) hD
    have a2 : D (d / 2 + d + d) := hB _ (by linarith) a1
    have a3 : ¬ D (d / 2 + d + d + d) := hA _ (by linarith) a2
    have a4 : D (d / 2 + d + d + d + d) := hB _ (by linarith) a3
    have h7 := htri (d / 2 + d) (by linarith) a1
    have : 3 * (d / 2 + d) = d / 2 + d + d + d + d := by ring
    rw [this] at h7
    exact h7 a4

theorem putnam_2022_b3
  (recolor : (ℝ → Prop) → (ℝ → Prop))
  (hrecolor : ∀ isred d, recolor isred d ↔ ∃ p q : ℝ, p > 0 ∧ q > 0 ∧ p < q ∧ isred p = isred q ∧ q - p = d) :
  (∀ isred, (∃ k, ∀ p > 0, (recolor^[k] isred) p)) ↔ putnam_2022_b3_solution := by
  refine ⟨fun _ => trivial, fun _ isred => ⟨2, fun p hp => ?_⟩⟩
  show recolor (recolor isred) p
  by_contra h
  exact key (recolor isred)
    (fun e f he hf h1 h2 => recolor_add recolor hrecolor isred e f he hf h1 h2)
    (fun e he h1 => not_recolor_three recolor hrecolor isred e he h1)
    p hp
    (alt_of_not_recolor recolor hrecolor (recolor isred) p hp h)

#print axioms putnam_2022_b3
