import Mathlib

open Topology Filter

/--
Let $L_1$ and $L_2$ be distinct lines in the plane. Prove that $L_1$ and $L_2$ intersect if and only if, for every real number $\lambda \neq 0$ and every point $P$ not on $L_1$ or $L_2$, there exist points $A_1$ on $L_1$ and $A_2$ on $L_2$ such that $\overrightarrow{PA_2}=\lambda \overrightarrow{PA_1}$.
-/
-- Two distinct lines that share a point have linearly independent directions.
lemma det_ne_zero_of_distinct_meet (v1 w1 v2 w2 : Fin 2 → ℝ)
    (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0)
    (hne : {p : Fin 2 → ℝ | ∃ t : ℝ, p = v1 + t • w1} ≠ {p | ∃ t : ℝ, p = v2 + t • w2})
    (hmeet : ∃ p : Fin 2 → ℝ, p ∈ {p : Fin 2 → ℝ | ∃ t : ℝ, p = v1 + t • w1} ∧
      p ∈ {p : Fin 2 → ℝ | ∃ t : ℝ, p = v2 + t • w2}) :
    w1 0 * w2 1 - w1 1 * w2 0 ≠ 0 := by
  have key : ∀ a b : Fin 2 → ℝ, b ≠ 0 → a 0 * b 1 - a 1 * b 0 = 0 →
      ∃ k : ℝ, a = k • b := by
    intro a b hb h
    by_cases h0 : b 0 = 0
    · have h1 : b 1 ≠ 0 := by
        intro h1; apply hb; ext i; fin_cases i
        · exact h0
        · exact h1
      have : a 0 * b 1 = 0 := by rw [h0] at h; linarith
      have ha : a 0 = 0 := by
        rcases mul_eq_zero.mp this with h' | h'
        · exact h'
        · exact absurd h' h1
      refine ⟨a 1 / b 1, ?_⟩
      ext i; fin_cases i
      · show a 0 = a 1 / b 1 * b 0
        rw [h0, mul_zero]; exact ha
      · show a 1 = a 1 / b 1 * b 1
        rw [div_mul_cancel₀ _ h1]
    · refine ⟨a 0 / b 0, ?_⟩
      ext i; fin_cases i
      · show a 0 = a 0 / b 0 * b 0
        rw [div_mul_cancel₀ _ h0]
      · show a 1 = a 0 / b 0 * b 1
        rw [div_mul_eq_mul_div, eq_div_iff h0]
        linarith
  intro hdet
  obtain ⟨p, ⟨s, hs⟩, ⟨t, ht⟩⟩ := hmeet
  obtain ⟨k, hk⟩ := key w1 w2 hw2 hdet
  obtain ⟨m, hm⟩ := key w2 w1 hw1 (by linarith)
  apply hne
  ext q
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨t + (u - s) * k, ?_⟩
    funext i
    have h1 := congrFun hs i
    have h2 := congrFun ht i
    have h3 := congrFun hk i
    have h4 := congrFun hu i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 ⊢
    rw [h3] at h1 h4
    linarith
  · rintro ⟨u, hu⟩
    refine ⟨s + (u - t) * m, ?_⟩
    funext i
    have h1 := congrFun hs i
    have h2 := congrFun ht i
    have h3 := congrFun hm i
    have h4 := congrFun hu i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 ⊢
    rw [h3] at h2 h4
    linarith
lemma solve_two_lines (w1 w2 : Fin 2 → ℝ) (hdet : w1 0 * w2 1 - w1 1 * w2 0 ≠ 0)
    (a b : Fin 2 → ℝ) : ∃ t s : ℝ, a + t • w1 = b + s • w2 := by
  obtain ⟨D, hD⟩ : ∃ D, D = w1 0 * w2 1 - w1 1 * w2 0 := ⟨_, rfl⟩
  have hD0 : D ≠ 0 := by rw [hD]; exact hdet
  obtain ⟨X, hX⟩ : ∃ X, X = (b 0 - a 0) * w2 1 - w2 0 * (b 1 - a 1) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = w1 1 * (b 0 - a 0) - w1 0 * (b 1 - a 1) := ⟨_, rfl⟩
  have key0 : a 0 * D + X * w1 0 = b 0 * D + Y * w2 0 := by
    rw [hD, hX, hY]; ring
  have key1 : a 1 * D + X * w1 1 = b 1 * D + Y * w2 1 := by
    rw [hD, hX, hY]; ring
  refine ⟨X / D, Y / D, ?_⟩
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a 0 + X / D * w1 0 = (a 0 * D + X * w1 0) / D := by
          field_simp
      _ = (b 0 * D + Y * w2 0) / D := by rw [key0]
      _ = b 0 + Y / D * w2 0 := by
          field_simp
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a 1 + X / D * w1 1 = (a 1 * D + X * w1 1) / D := by
          field_simp
      _ = (b 1 * D + Y * w2 1) / D := by rw [key1]
      _ = b 1 + Y / D * w2 1 := by
          field_simp
lemma exists_not_mem_two_lines (v1 w1 v2 w2 : Fin 2 → ℝ) (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0) :
    ∃ P : Fin 2 → ℝ, P ∉ {p : Fin 2 → ℝ | ∃ t : ℝ, p = v1 + t • w1} ∧
      P ∉ {p : Fin 2 → ℝ | ∃ t : ℝ, p = v2 + t • w2} := by
  by_contra h
  have key : ∀ (v w p : Fin 2 → ℝ), (∃ t : ℝ, p = v + t • w) →
      w 0 * (p 1 - v 1) - w 1 * (p 0 - v 0) = 0 := by
    rintro v w p ⟨t, rfl⟩
    simp
    ring
  have h' : ∀ P : Fin 2 → ℝ, (∃ t : ℝ, P = v1 + t • w1) ∨ (∃ t : ℝ, P = v2 + t • w2) := by
    intro P
    by_contra hc
    apply h
    exact ⟨P, fun h1 => hc (Or.inl h1), fun h2 => hc (Or.inr h2)⟩
  have H : ∀ x y : ℝ, (w1 0 * (y - v1 1) - w1 1 * (x - v1 0) = 0) ∨
      (w2 0 * (y - v2 1) - w2 1 * (x - v2 0) = 0) := by
    intro x y
    rcases h' ![x, y] with h1 | h2
    · left
      have := key v1 w1 _ h1
      simpa using this
    · right
      have := key v2 w2 _ h2
      simpa using this
  have hz1 : w1 0 = 0 → w1 1 = 0 → False := fun a b =>
    hw1 (by ext i; fin_cases i <;> simp [a, b])
  have hz2 : w2 0 = 0 → w2 1 = 0 → False := fun a b =>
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
  (lines : Set (Set (Fin 2 → ℝ)))
  (L1 L2 : Set (Fin 2 → ℝ))
  (L1L2lines : L1 ∈ lines ∧ L2 ∈ lines)
  (L1L2distinct : L1 ≠ L2)
  (hlines : lines = {L | ∃ v w : Fin 2 → ℝ, w ≠ 0 ∧ L = {p | ∃ t : ℝ, p = v + t • w}}) :
  L1 ∩ L2 ≠ ∅ ↔ (∀ lambda : ℝ, lambda ≠ 0 →
    ∀ P, (P ∉ L1 ∧ P ∉ L2) → ∃ A1 A2, A1 ∈ L1 ∧ A2 ∈ L2 ∧ (A2 - P = lambda • (A1 - P))) := by
  have h1 := L1L2lines.1
  have h2 := L1L2lines.2
  rw [hlines] at h1 h2
  obtain ⟨v1, w1, hw1, rfl⟩ := h1
  obtain ⟨v2, w2, hw2, rfl⟩ := h2
  constructor
  · intro hne lam hlam P _
    obtain ⟨Q, hQ1, hQ2⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hdet := det_ne_zero_of_distinct_meet v1 w1 v2 w2 hw1 hw2 L1L2distinct ⟨Q, hQ1, hQ2⟩
    obtain ⟨t, s, hts⟩ := solve_two_lines w1 w2 hdet (P + lam • (v1 - P)) v2
    refine ⟨v1 + (t / lam) • w1, v2 + s • w2, ⟨t / lam, rfl⟩, ⟨s, rfl⟩, ?_⟩
    rw [← hts]
    have hc : lam * (t / lam) = t := by field_simp
    simp only [smul_sub, smul_add, smul_smul, hc]
    abel
  · intro h hempty
    obtain ⟨P, hP1, hP2⟩ := exists_not_mem_two_lines v1 w1 v2 w2 hw1 hw2
    obtain ⟨A1, A2, hA1, hA2, hA⟩ := h 1 one_ne_zero P ⟨hP1, hP2⟩
    rw [one_smul, sub_left_inj] at hA
    rw [hA] at hA2
    have hmem := Set.mem_inter hA1 hA2
    rw [hempty] at hmem
    simp at hmem

#print axioms putnam_2017_b1
