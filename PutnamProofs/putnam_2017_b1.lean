import Mathlib

open Topology Filter

/--
Let $L_1$ and $L_2$ be distinct lines in the plane. Prove that $L_1$ and $L_2$ intersect if and only if, for every real number $\lambda \neq 0$ and every point $P$ not on $L_1$ or $L_2$, there exist points $A_1$ on $L_1$ and $A_2$ on $L_2$ such that $\overrightarrow{PA_2}=\lambda \overrightarrow{PA_1}$.
-/
-- Two distinct lines that share a point have linearly independent directions.
lemma det_ne_zero_of_distinct_meet (v1 w1 v2 w2 : Fin 2 â†’ â„)
    (hw1 : w1 â‰  0) (hw2 : w2 â‰  0)
    (hne : {p : Fin 2 â†’ â„ | âˆƒ t : â„, p = v1 + t â€¢ w1} â‰  {p | âˆƒ t : â„, p = v2 + t â€¢ w2})
    (hmeet : âˆƒ p : Fin 2 â†’ â„, p âˆˆ {p : Fin 2 â†’ â„ | âˆƒ t : â„, p = v1 + t â€¢ w1} âˆ§
      p âˆˆ {p : Fin 2 â†’ â„ | âˆƒ t : â„, p = v2 + t â€¢ w2}) :
    w1 0 * w2 1 - w1 1 * w2 0 â‰  0 := by
  have key : âˆ€ a b : Fin 2 â†’ â„, b â‰  0 â†’ a 0 * b 1 - a 1 * b 0 = 0 â†’
      âˆƒ k : â„, a = k â€¢ b := by
    intro a b hb h
    by_cases h0 : b 0 = 0
    Â· have h1 : b 1 â‰  0 := by
        intro h1; apply hb; ext i; fin_cases i
        Â· exact h0
        Â· exact h1
      have : a 0 * b 1 = 0 := by rw [h0] at h; linarith
      have ha : a 0 = 0 := by
        rcases mul_eq_zero.mp this with h' | h'
        Â· exact h'
        Â· exact absurd h' h1
      refine âŸ¨a 1 / b 1, ?_âŸ©
      ext i; fin_cases i
      Â· show a 0 = a 1 / b 1 * b 0
        rw [h0, mul_zero]; exact ha
      Â· show a 1 = a 1 / b 1 * b 1
        rw [div_mul_cancelâ‚€ _ h1]
    Â· refine âŸ¨a 0 / b 0, ?_âŸ©
      ext i; fin_cases i
      Â· show a 0 = a 0 / b 0 * b 0
        rw [div_mul_cancelâ‚€ _ h0]
      Â· show a 1 = a 0 / b 0 * b 1
        rw [div_mul_eq_mul_div, eq_div_iff h0]
        linarith
  intro hdet
  obtain âŸ¨p, âŸ¨s, hsâŸ©, âŸ¨t, htâŸ©âŸ© := hmeet
  obtain âŸ¨k, hkâŸ© := key w1 w2 hw2 hdet
  obtain âŸ¨m, hmâŸ© := key w2 w1 hw1 (by linarith)
  apply hne
  ext q
  constructor
  Â· rintro âŸ¨u, huâŸ©
    refine âŸ¨t + (u - s) * k, ?_âŸ©
    funext i
    have h1 := congrFun hs i
    have h2 := congrFun ht i
    have h3 := congrFun hk i
    have h4 := congrFun hu i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 âŠ¢
    rw [h3] at h1 h4
    linarith
  Â· rintro âŸ¨u, huâŸ©
    refine âŸ¨s + (u - t) * m, ?_âŸ©
    funext i
    have h1 := congrFun hs i
    have h2 := congrFun ht i
    have h3 := congrFun hm i
    have h4 := congrFun hu i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 âŠ¢
    rw [h3] at h2 h4
    linarith
lemma solve_two_lines (w1 w2 : Fin 2 â†’ â„) (hdet : w1 0 * w2 1 - w1 1 * w2 0 â‰  0)
    (a b : Fin 2 â†’ â„) : âˆƒ t s : â„, a + t â€¢ w1 = b + s â€¢ w2 := by
  obtain âŸ¨D, hDâŸ© : âˆƒ D, D = w1 0 * w2 1 - w1 1 * w2 0 := âŸ¨_, rflâŸ©
  have hD0 : D â‰  0 := by rw [hD]; exact hdet
  obtain âŸ¨X, hXâŸ© : âˆƒ X, X = (b 0 - a 0) * w2 1 - w2 0 * (b 1 - a 1) := âŸ¨_, rflâŸ©
  obtain âŸ¨Y, hYâŸ© : âˆƒ Y, Y = w1 1 * (b 0 - a 0) - w1 0 * (b 1 - a 1) := âŸ¨_, rflâŸ©
  have key0 : a 0 * D + X * w1 0 = b 0 * D + Y * w2 0 := by
    rw [hD, hX, hY]; ring
  have key1 : a 1 * D + X * w1 1 = b 1 * D + Y * w2 1 := by
    rw [hD, hX, hY]; ring
  refine âŸ¨X / D, Y / D, ?_âŸ©
  refine funext (Fin.forall_fin_two.mpr âŸ¨?_, ?_âŸ©)
  Â· simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a 0 + X / D * w1 0 = (a 0 * D + X * w1 0) / D := by
          field_simp
      _ = (b 0 * D + Y * w2 0) / D := by rw [key0]
      _ = b 0 + Y / D * w2 0 := by
          field_simp
  Â· simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a 1 + X / D * w1 1 = (a 1 * D + X * w1 1) / D := by
          field_simp
      _ = (b 1 * D + Y * w2 1) / D := by rw [key1]
      _ = b 1 + Y / D * w2 1 := by
          field_simp
lemma exists_not_mem_two_lines (v1 w1 v2 w2 : Fin 2 â†’ â„) (hw1 : w1 â‰  0) (hw2 : w2 â‰  0) :
    âˆƒ P : Fin 2 â†’ â„, P âˆ‰ {p : Fin 2 â†’ â„ | âˆƒ t : â„, p = v1 + t â€¢ w1} âˆ§
      P âˆ‰ {p : Fin 2 â†’ â„ | âˆƒ t : â„, p = v2 + t â€¢ w2} := by
  by_contra h
  have key : âˆ€ (v w p : Fin 2 â†’ â„), (âˆƒ t : â„, p = v + t â€¢ w) â†’
      w 0 * (p 1 - v 1) - w 1 * (p 0 - v 0) = 0 := by
    rintro v w p âŸ¨t, rflâŸ©
    simp
    ring
  have h' : âˆ€ P : Fin 2 â†’ â„, (âˆƒ t : â„, P = v1 + t â€¢ w1) âˆ¨ (âˆƒ t : â„, P = v2 + t â€¢ w2) := by
    intro P
    by_contra hc
    apply h
    exact âŸ¨P, fun h1 => hc (Or.inl h1), fun h2 => hc (Or.inr h2)âŸ©
  have H : âˆ€ x y : â„, (w1 0 * (y - v1 1) - w1 1 * (x - v1 0) = 0) âˆ¨
      (w2 0 * (y - v2 1) - w2 1 * (x - v2 0) = 0) := by
    intro x y
    rcases h' ![x, y] with h1 | h2
    Â· left
      have := key v1 w1 _ h1
      simpa using this
    Â· right
      have := key v2 w2 _ h2
      simpa using this
  have hz1 : w1 0 = 0 â†’ w1 1 = 0 â†’ False := fun a b =>
    hw1 (by ext i; fin_cases i <;> simp [a, b])
  have hz2 : w2 0 = 0 â†’ w2 1 = 0 â†’ False := fun a b =>
    hw2 (by ext i; fin_cases i <;> simp [a, b])
  have h0 := H 0 0
  have h1 := H 1 1
  have h2 := H 2 4
  have h3 := H 3 9
  have h4 := H 4 16
  rcases h0 with a | a <;> rcases h1 with b | b <;> rcases h2 with c | c <;>
    rcases h3 with d | d <;> rcases h4 with e | e <;>
    first
    | exact hz1 (by linarith) (by linarith)
    | exact hz2 (by linarith) (by linarith)

theorem putnam_2017_b1
  (lines : Set (Set (Fin 2 â†’ â„)))
  (L1 L2 : Set (Fin 2 â†’ â„))
  (L1L2lines : L1 âˆˆ lines âˆ§ L2 âˆˆ lines)
  (L1L2distinct : L1 â‰  L2)
  (hlines : lines = {L | âˆƒ v w : Fin 2 â†’ â„, w â‰  0 âˆ§ L = {p | âˆƒ t : â„, p = v + t â€¢ w}}) :
  L1 âˆ© L2 â‰  âˆ… â†” (âˆ€ lambda : â„, lambda â‰  0 â†’
    âˆ€ P, (P âˆ‰ L1 âˆ§ P âˆ‰ L2) â†’ âˆƒ A1 A2, A1 âˆˆ L1 âˆ§ A2 âˆˆ L2 âˆ§ (A2 - P = lambda â€¢ (A1 - P))) := by
  have h1 := L1L2lines.1
  have h2 := L1L2lines.2
  rw [hlines] at h1 h2
  obtain âŸ¨v1, w1, hw1, rflâŸ© := h1
  obtain âŸ¨v2, w2, hw2, rflâŸ© := h2
  constructor
  Â· intro hne lam hlam P _
    obtain âŸ¨Q, hQ1, hQ2âŸ© := Set.nonempty_iff_ne_empty.mpr hne
    have hdet := det_ne_zero_of_distinct_meet v1 w1 v2 w2 hw1 hw2 L1L2distinct âŸ¨Q, hQ1, hQ2âŸ©
    obtain âŸ¨t, s, htsâŸ© := solve_two_lines w1 w2 hdet (P + lam â€¢ (v1 - P)) v2
    refine âŸ¨v1 + (t / lam) â€¢ w1, v2 + s â€¢ w2, âŸ¨t / lam, rflâŸ©, âŸ¨s, rflâŸ©, ?_âŸ©
    rw [â† hts]
    have hc : lam * (t / lam) = t := by field_simp
    simp only [smul_sub, smul_add, smul_smul, hc]
    abel
  Â· intro h hempty
    obtain âŸ¨P, hP1, hP2âŸ© := exists_not_mem_two_lines v1 w1 v2 w2 hw1 hw2
    obtain âŸ¨A1, A2, hA1, hA2, hAâŸ© := h 1 one_ne_zero P âŸ¨hP1, hP2âŸ©
    rw [one_smul, sub_left_inj] at hA
    rw [hA] at hA2
    have hmem := Set.mem_inter hA1 hA2
    rw [hempty] at hmem
    simp at hmem

#print axioms putnam_2017_b1
