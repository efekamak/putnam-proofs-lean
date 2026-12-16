import Mathlib

open Filter Topology

-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2021_a1_solution : ℕ := 578
/--
A grasshopper starts at the origin in the coordinate plane and makes a sequence of hops.
Each hop has length $5$, and after each hop the grasshopper is at a point whose coordinates are both integers; thus, there are $12$ possible locations for the grasshopper after the first hop.
What is the smallest number of hops needed for the grasshopper to reach the point $(2021, 2021)$?
-/
lemma step_sum_le (p q : ℤ × ℤ) (h : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 25) :
    q.1 + q.2 ≤ p.1 + p.2 + 7 := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only at h ⊢
  by_contra hc
  push_neg at hc
  have h8 : 8 ≤ (q1 + q2) - (p1 + p2) := by omega
  have h64 : 64 ≤ ((q1 + q2) - (p1 + p2)) ^ 2 := by nlinarith
  nlinarith [sq_nonneg ((p1 - q1) - (p2 - q2))]
lemma sum_bound (l : List (ℤ × ℤ)) (p : ℤ × ℤ)
    (h : (p :: l).IsChain fun p q ↦ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 25)
    (hl : l ≠ []) :
    l.getLast!.1 + l.getLast!.2 ≤ p.1 + p.2 + 7 * (l.length : ℤ) := by
  induction l generalizing p with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil =>
      rw [List.isChain_cons_cons] at h
      have h1 := step_sum_le p a h.1
      have e : [a].getLast! = a := by first | rfl | simp
      rw [e]
      simp
      linarith
    | cons b t' =>
      rw [List.isChain_cons_cons] at h
      have h1 := step_sum_le p a h.1
      have h2 := ih a h.2 (by simp)
      have e : (a :: b :: t').getLast! = (b :: t').getLast! := by
        first | rfl | simp [List.getLast!]
      rw [e]
      have hlen : ((a :: b :: t').length : ℤ) = ((b :: t').length : ℤ) + 1 := by
        simp
      rw [hlen]
      linarith
lemma chain_of_fun {α : Type*} (f : ℕ → α) (R : α → α → Prop) (n : ℕ)
    (h : ∀ i, R (f i) (f (i + 1))) :
    ((List.range (n + 1)).map f).IsChain R := by
  have key : ∀ n a : ℕ, ((List.range' a (n + 1)).map f).IsChain R := by
    intro n
    induction n with
    | zero =>
      intro a
      simp
    | succ n ih =>
      intro a
      have ih' := ih (a + 1)
      simp only [List.range'_succ, List.map_cons] at ih' ⊢
      first
        | exact List.isChain_cons_cons.mpr ⟨h a, ih'⟩
        | exact List.IsChain.cons_cons ih' (h a)
  rw [List.range_eq_range']
  exact key n 0
def hopPt (i : ℕ) : ℤ × ℤ :=
  if i = 0 then (0, 0)
  else if i = 1 then (5, 0)
  else if i % 2 = 0 then (5 + 7 * (((i - 2) / 2 : ℕ) : ℤ), 5 + 7 * (((i - 2) / 2 : ℕ) : ℤ))
  else (8 + 7 * (((i - 3) / 2 : ℕ) : ℤ), 9 + 7 * (((i - 3) / 2 : ℕ) : ℤ))

-- Consecutive points of the explicit path are at distance 5.
lemma hopPt_step (i : ℕ) :
    ((hopPt i).1 - (hopPt (i + 1)).1) ^ 2 + ((hopPt i).2 - (hopPt (i + 1)).2) ^ 2 = 25 := by
  rcases Nat.lt_or_ge i 2 with h | h
  · interval_cases i <;> first | norm_num [hopPt] | decide
  · obtain ⟨k, hk | hk⟩ : ∃ k, i = 2*k+2 ∨ i = 2*k+3 := ⟨(i-2)/2, by omega⟩
    · subst hk
      have e1 : (2*k+2-2)/2 = k := by omega
      have e2 : (2*k+2+1-3)/2 = k := by omega
      have h1 : hopPt (2*k+2) = (5+7*(k:ℤ), 5+7*(k:ℤ)) := by
        rw [hopPt, if_neg (by omega), if_neg (by omega), if_pos (by omega), e1]
      have h2 : hopPt (2*k+2+1) = (8+7*(k:ℤ), 9+7*(k:ℤ)) := by
        rw [hopPt, if_neg (by omega), if_neg (by omega), if_neg (by omega), e2]
      rw [h1, h2]
      dsimp only
      ring
    · subst hk
      have e1 : (2*k+3-3)/2 = k := by omega
      have e2 : (2*k+3+1-2)/2 = k+1 := by omega
      have h1 : hopPt (2*k+3) = (8+7*(k:ℤ), 9+7*(k:ℤ)) := by
        rw [hopPt, if_neg (by omega), if_neg (by omega), if_neg (by omega), e1]
      have h2 : hopPt (2*k+3+1) = (12+7*(k:ℤ), 12+7*(k:ℤ)) := by
        rw [hopPt, if_neg (by omega), if_neg (by omega), if_pos (by omega), e2]
        push_cast
        simp only [Prod.mk.injEq]
        constructor <;> ring
      rw [h1, h2]
      dsimp only
      ring
lemma hopPt_last :
    ((List.range 578).map (fun i => hopPt (i + 1))).getLast! = (2021, 2021) := by
  decide +kernel

theorem putnam_2021_a1
    (P : List (ℤ × ℤ) → Prop)
    (P_def : ∀ l, P l ↔ l.IsChain fun p q ↦ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 25) :
    IsLeast
      {k | ∃ l, P ((0, 0) :: l) ∧ l.getLast! = (2021, 2021) ∧ l.length = k}
      putnam_2021_a1_solution := by
  constructor
  · refine ⟨(List.range 578).map (fun i => hopPt (i + 1)), ?_, hopPt_last, by simp⟩
    rw [P_def]
    have h := chain_of_fun hopPt
      (fun p q ↦ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 25) 578 hopPt_step
    have h0 : hopPt 0 = (0, 0) := by simp [hopPt]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, h0] at h
    exact h
  · rintro k ⟨l, hP, hlast, hlen⟩
    rw [P_def] at hP
    have hl : l ≠ [] := by
      rintro rfl
      simp [List.getLast!] at hlast
      first
        | exact absurd hlast (by decide)
        | simp [default, Prod.ext_iff] at hlast
    have hb := sum_bound l (0, 0) hP hl
    rw [hlast] at hb
    norm_num at hb
    show 578 ≤ k
    omega

#print axioms putnam_2021_a1
