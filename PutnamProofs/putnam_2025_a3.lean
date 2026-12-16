import Mathlib

open Finset Function

-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2025_a3_solution : ℕ → Prop := fun _ => False

def GameString (n : ℕ) := Fin n → Fin 3

def initialState (n : ℕ) : GameString n := fun _ => 0

def isValidMove {n : ℕ} (s1 s2 : GameString n) : Prop :=
  (∃! i : Fin n, s1 i ≠ s2 i) ∧
  ∀ i : Fin n, s1 i ≠ s2 i →
    ((s1 i).val + 1 = (s2 i).val ∨ (s2 i).val + 1 = (s1 i).val)

def IsValidGamePlay {n : ℕ} (play : List (GameString n)) : Prop :=
  (initialState n :: play).IsChain isValidMove ∧
  (initialState n :: play).Nodup

inductive HasWinningStrategy (n : ℕ) : List (GameString n) → Prop where
  | win (play : List (GameString n)) (s : GameString n) :
      IsValidGamePlay (play ++ [s]) →
      (∀ s', IsValidGamePlay (play ++ [s, s']) → HasWinningStrategy n (play ++ [s, s'])) →
      HasWinningStrategy n play

def AliceHasWinningStrategy (n : ℕ) : Prop := HasWinningStrategy n []

/--
Alice and Bob play a game with a string of $n$ digits, each of which is restricted
to be 0, 1, or 2. Initially all the digits are 0. A legal move is to add or subtract 1
from one digit to create a new string that has not appeared before. A player with no
legal move loses, and the other player wins. Alice goes first, and the players alternate
moves. For each $n \ge 1$, determine which player has a strategy that guarantees winning.
-/
-- A perfect matching on the non-initial strings, using adjacent moves.
lemma exists_pairing (n : ℕ) :
    ∃ m : GameString n → GameString n,
      ∀ s : GameString n, s ≠ initialState n →
        isValidMove s (m s) ∧ m (m s) = s ∧ m s ≠ initialState n := by
  classical
  let m : GameString n → GameString n :=
    fun s i => if s i ≠ 0 ∧ ∀ j < i, s j = 0 then -s i else s i
  have key : ∀ t : GameString n, ∀ i0, t i0 ≠ 0 → (∀ j < i0, t j = 0) →
      ∀ j, m t j = if j = i0 then -t i0 else t j := by
    intro t i0 h1 h2 j
    show (if t j ≠ 0 ∧ ∀ k < j, t k = 0 then -t j else t j) = _
    by_cases hj : j = i0
    · subst hj
      rw [if_pos ⟨h1, h2⟩, if_pos rfl]
    · rw [if_neg hj, if_neg]
      rintro ⟨h3, h4⟩
      rcases lt_or_gt_of_ne hj with h | h
      · exact h3 (h2 j h)
      · exact h1 (h4 i0 h)
  have neg_ne : ∀ x : Fin 3, x ≠ 0 → -x ≠ x := by decide
  have neg_ne0 : ∀ x : Fin 3, x ≠ 0 → -x ≠ 0 := by decide
  have negneg : ∀ x : Fin 3, - -x = x := by decide
  have vals : ∀ x : Fin 3, x ≠ 0 →
      (x.val + 1 = (-x).val ∨ (-x).val + 1 = x.val) := by decide
  refine ⟨m, fun s hs => ?_⟩
  have hex : ∃ i, s i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hs (funext h)
  obtain ⟨i0, hi0, hmin⟩ := WellFounded.has_min wellFounded_lt {i | s i ≠ 0} hex
  have h2 : ∀ j < i0, s j = 0 := fun j hj => by
    by_contra h
    exact hmin j h hj
  have hk := key s i0 hi0 h2
  have hm0 : m s i0 = -s i0 := by rw [hk]; simp
  have h2' : ∀ j < i0, m s j = 0 := fun j hj => by
    rw [hk, if_neg (ne_of_lt hj)]; exact h2 j hj
  have hk2 := key (m s) i0 (by rw [hm0]; exact neg_ne0 _ hi0) h2'
  refine ⟨⟨⟨i0, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · show s i0 ≠ m s i0
    rw [hm0]; exact (neg_ne _ hi0).symm
  · intro j hj
    have hj' : s j ≠ m s j := hj
    by_contra hne
    apply hj'
    rw [hk, if_neg hne]
  · intro j hj
    have : j = i0 := by
      by_contra hne
      apply hj
      rw [hk, if_neg hne]
    subst this
    rw [hm0]
    exact vals _ hi0
  · funext j
    rw [hk2, hm0]
    by_cases hj : j = i0
    · subst hj; rw [if_pos rfl, negneg]
    · rw [if_neg hj, hk, if_neg hj]
  · intro h
    apply neg_ne0 _ hi0
    have := congrFun h i0
    rw [hm0] at this
    exact this
lemma isValidMove_ne {n : ℕ} {s t : GameString n} (h : isValidMove s t) : s ≠ t := by
  intro heq
  obtain ⟨⟨i, hi, _⟩, _⟩ := h
  subst heq
  exact hi rfl
lemma extend_valid (n : ℕ) (m : GameString n → GameString n)
    (hm : ∀ s : GameString n, s ≠ initialState n →
        isValidMove s (m s) ∧ m (m s) = s ∧ m s ≠ initialState n)
    (l : List (GameString n)) (s : GameString n)
    (hv : IsValidGamePlay (l.flatMap (fun a => [a, m a]) ++ [s])) :
    IsValidGamePlay (l.flatMap (fun a => [a, m a]) ++ [s, m s]) := by
  obtain ⟨hc, hn⟩ := hv
  have hn1 := List.nodup_cons.mp hn
  have hinit : initialState n ∉ l.flatMap (fun a => [a, m a]) ++ [s] := hn1.1
  have hn2 : (l.flatMap (fun a => [a, m a]) ++ [s]).Nodup := hn1.2
  have hsL : s ∉ l.flatMap (fun a => [a, m a]) := by
    have this : (s :: l.flatMap (fun a => [a, m a])).Nodup :=
      List.nodup_append_comm.mp hn2
    exact (List.nodup_cons.mp this).1
  have hsne : s ≠ initialState n := by
    intro h
    apply hinit
    simp [h]
  obtain ⟨h1, h2, h3⟩ := hm s hsne
  have hinitL : initialState n ∉ l.flatMap (fun a => [a, m a]) :=
    fun h => hinit (List.mem_append_left _ h)
  have hnot : m s ∉ initialState n :: (l.flatMap (fun a => [a, m a]) ++ [s]) := by
    intro h
    rw [List.mem_cons, List.mem_append, List.mem_singleton] at h
    rcases h with h | h | h
    · exact h3 h
    · obtain ⟨a, ha, h'⟩ := List.mem_flatMap.mp h
      have haL : a ∈ l.flatMap (fun a => [a, m a]) :=
        List.mem_flatMap.mpr ⟨a, ha, by simp⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      rcases h' with h' | h'
      · have hh : m a = s := by rw [← h']; exact h2
        apply hsL
        exact List.mem_flatMap.mpr ⟨a, ha, by simp [hh]⟩
      · have ha0 : a ≠ initialState n := by
          rintro rfl
          exact hinitL haL
        have hsa : s = a := by
          calc s = m (m s) := h2.symm
            _ = m (m a) := by rw [h']
            _ = a := (hm a ha0).2.1
        apply hsL
        rw [hsa]
        exact haL
    · exact isValidMove_ne h1 h.symm
  have e : initialState n :: (l.flatMap (fun a => [a, m a]) ++ [s, m s])
      = (initialState n :: (l.flatMap (fun a => [a, m a]) ++ [s])) ++ [m s] := by
    simp
  have hl : (initialState n :: (l.flatMap (fun a => [a, m a]) ++ [s])).getLast? = some s := by
    first
      | simp
      | (rw [← List.cons_append]; exact List.getLast?_concat ..)
      | (rw [← List.cons_append]; simp [List.getLast?_append])
  refine ⟨?_, ?_⟩
  · rw [e, List.isChain_append]
    refine ⟨hc, List.isChain_singleton _, ?_⟩
    intro x hx y hy
    rw [hl] at hx
    simp at hx hy
    subst hx
    subst hy
    exact h1
  · rw [e, List.nodup_append_comm]
    exact List.nodup_cons.mpr ⟨hnot, hn⟩
lemma bob_wins (n : ℕ) (m : GameString n → GameString n)
    (hm : ∀ s : GameString n, s ≠ initialState n →
        isValidMove s (m s) ∧ m (m s) = s ∧ m s ≠ initialState n) :
    ∀ p : List (GameString n), HasWinningStrategy n p →
      ∀ l : List (GameString n), p = l.flatMap (fun a => [a, m a]) → False := by
  intro p h
  induction h with
  | win p s hv hall ih =>
    intro l hl
    subst hl
    exact ih (m s) (extend_valid n m hm l s hv) (l ++ [s]) (by simp)

theorem putnam_2025_a3 (n : ℕ) (hn : 1 ≤ n) :
    putnam_2025_a3_solution n ↔ AliceHasWinningStrategy n := by
  constructor
  · intro h
    exact (h : False).elim
  · intro h
    obtain ⟨m, hm⟩ := exists_pairing n
    exact (bob_wins n m hm [] h [] (by simp)).elim

#print axioms putnam_2025_a3
