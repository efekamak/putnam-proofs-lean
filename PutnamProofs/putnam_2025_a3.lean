import Mathlib

open Finset Function

-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2025_a3_solution : â„• â†’ Prop := fun _ => False

def GameString (n : â„•) := Fin n â†’ Fin 3

def initialState (n : â„•) : GameString n := fun _ => 0

def isValidMove {n : â„•} (s1 s2 : GameString n) : Prop :=
  (âˆƒ! i : Fin n, s1 i â‰  s2 i) âˆ§
  âˆ€ i : Fin n, s1 i â‰  s2 i â†’
    ((s1 i).val + 1 = (s2 i).val âˆ¨ (s2 i).val + 1 = (s1 i).val)

def IsValidGamePlay {n : â„•} (play : List (GameString n)) : Prop :=
  (initialState n :: play).IsChain isValidMove âˆ§
  (initialState n :: play).Nodup

inductive HasWinningStrategy (n : â„•) : List (GameString n) â†’ Prop where
  | win (play : List (GameString n)) (s : GameString n) :
      IsValidGamePlay (play ++ [s]) â†’
      (âˆ€ s', IsValidGamePlay (play ++ [s, s']) â†’ HasWinningStrategy n (play ++ [s, s'])) â†’
      HasWinningStrategy n play

def AliceHasWinningStrategy (n : â„•) : Prop := HasWinningStrategy n []

/--
Alice and Bob play a game with a string of $n$ digits, each of which is restricted
to be 0, 1, or 2. Initially all the digits are 0. A legal move is to add or subtract 1
from one digit to create a new string that has not appeared before. A player with no
legal move loses, and the other player wins. Alice goes first, and the players alternate
moves. For each $n \ge 1$, determine which player has a strategy that guarantees winning.
-/
-- A perfect matching on the non-initial strings, using adjacent moves.
lemma exists_pairing (n : â„•) :
    âˆƒ m : GameString n â†’ GameString n,
      âˆ€ s : GameString n, s â‰  initialState n â†’
        isValidMove s (m s) âˆ§ m (m s) = s âˆ§ m s â‰  initialState n := by
  classical
  let m : GameString n â†’ GameString n :=
    fun s i => if s i â‰  0 âˆ§ âˆ€ j < i, s j = 0 then -s i else s i
  have key : âˆ€ t : GameString n, âˆ€ i0, t i0 â‰  0 â†’ (âˆ€ j < i0, t j = 0) â†’
      âˆ€ j, m t j = if j = i0 then -t i0 else t j := by
    intro t i0 h1 h2 j
    show (if t j â‰  0 âˆ§ âˆ€ k < j, t k = 0 then -t j else t j) = _
    by_cases hj : j = i0
    Â· subst hj
      rw [if_pos âŸ¨h1, h2âŸ©, if_pos rfl]
    Â· rw [if_neg hj, if_neg]
      rintro âŸ¨h3, h4âŸ©
      rcases lt_or_gt_of_ne hj with h | h
      Â· exact h3 (h2 j h)
      Â· exact h1 (h4 i0 h)
  have neg_ne : âˆ€ x : Fin 3, x â‰  0 â†’ -x â‰  x := by decide
  have neg_ne0 : âˆ€ x : Fin 3, x â‰  0 â†’ -x â‰  0 := by decide
  have negneg : âˆ€ x : Fin 3, - -x = x := by decide
  have vals : âˆ€ x : Fin 3, x â‰  0 â†’
      (x.val + 1 = (-x).val âˆ¨ (-x).val + 1 = x.val) := by decide
  refine âŸ¨m, fun s hs => ?_âŸ©
  have hex : âˆƒ i, s i â‰  0 := by
    by_contra h
    push_neg at h
    exact hs (funext h)
  obtain âŸ¨i0, hi0, hminâŸ© := WellFounded.has_min wellFounded_lt {i | s i â‰  0} hex
  have h2 : âˆ€ j < i0, s j = 0 := fun j hj => by
    by_contra h
    exact hmin j h hj
  have hk := key s i0 hi0 h2
  have hm0 : m s i0 = -s i0 := by rw [hk]; simp
  have h2' : âˆ€ j < i0, m s j = 0 := fun j hj => by
    rw [hk, if_neg (ne_of_lt hj)]; exact h2 j hj
  have hk2 := key (m s) i0 (by rw [hm0]; exact neg_ne0 _ hi0) h2'
  refine âŸ¨âŸ¨âŸ¨i0, ?_, ?_âŸ©, ?_âŸ©, ?_, ?_âŸ©
  Â· show s i0 â‰  m s i0
    rw [hm0]; exact (neg_ne _ hi0).symm
  Â· intro j hj
    have hj' : s j â‰  m s j := hj
    by_contra hne
    apply hj'
    rw [hk, if_neg hne]
  Â· intro j hj
    have : j = i0 := by
      by_contra hne
      apply hj
      rw [hk, if_neg hne]
    subst this
    rw [hm0]
    exact vals _ hi0
  Â· funext j
    rw [hk2, hm0]
    by_cases hj : j = i0
    Â· subst hj; rw [if_pos rfl, negneg]
    Â· rw [if_neg hj, hk, if_neg hj]
  Â· intro h
    apply neg_ne0 _ hi0
    have := congrFun h i0
    rw [hm0] at this
    exact this
lemma isValidMove_ne {n : â„•} {s t : GameString n} (h : isValidMove s t) : s â‰  t := by
  intro heq
  obtain âŸ¨âŸ¨i, hi, _âŸ©, _âŸ© := h
  subst heq
  exact hi rfl
lemma extend_valid (n : â„•) (m : GameString n â†’ GameString n)
    (hm : âˆ€ s : GameString n, s â‰  initialState n â†’
        isValidMove s (m s) âˆ§ m (m s) = s âˆ§ m s â‰  initialState n)
    (l : List (GameString n)) (s : GameString n)
    (hv : IsValidGamePlay (l.flatMap (fun a => [a, m a]) ++ [s])) :
    IsValidGamePlay (l.flatMap (fun a => [a, m a]) ++ [s, m s]) := by
  obtain âŸ¨hc, hnâŸ© := hv
  have hn1 := List.nodup_cons.mp hn
  have hinit : initialState n âˆ‰ l.flatMap (fun a => [a, m a]) ++ [s] := hn1.1
  have hn2 : (l.flatMap (fun a => [a, m a]) ++ [s]).Nodup := hn1.2
  have hsL : s âˆ‰ l.flatMap (fun a => [a, m a]) := by
    have this : (s :: l.flatMap (fun a => [a, m a])).Nodup :=
      List.nodup_append_comm.mp hn2
    exact (List.nodup_cons.mp this).1
  have hsne : s â‰  initialState n := by
    intro h
    apply hinit
    simp [h]
  obtain âŸ¨h1, h2, h3âŸ© := hm s hsne
  have hinitL : initialState n âˆ‰ l.flatMap (fun a => [a, m a]) :=
    fun h => hinit (List.mem_append_left _ h)
  have hnot : m s âˆ‰ initialState n :: (l.flatMap (fun a => [a, m a]) ++ [s]) := by
    intro h
    rw [List.mem_cons, List.mem_append, List.mem_singleton] at h
    rcases h with h | h | h
    Â· exact h3 h
    Â· obtain âŸ¨a, ha, h'âŸ© := List.mem_flatMap.mp h
      have haL : a âˆˆ l.flatMap (fun a => [a, m a]) :=
        List.mem_flatMap.mpr âŸ¨a, ha, by simpâŸ©
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      rcases h' with h' | h'
      Â· have hh : m a = s := by rw [â† h']; exact h2
        apply hsL
        exact List.mem_flatMap.mpr âŸ¨a, ha, by simp [hh]âŸ©
      Â· have ha0 : a â‰  initialState n := by
          rintro rfl
          exact hinitL haL
        have hsa : s = a := by
          calc s = m (m s) := h2.symm
            _ = m (m a) := by rw [h']
            _ = a := (hm a ha0).2.1
        apply hsL
        rw [hsa]
        exact haL
    Â· exact isValidMove_ne h1 h.symm
  have e : initialState n :: (l.flatMap (fun a => [a, m a]) ++ [s, m s])
      = (initialState n :: (l.flatMap (fun a => [a, m a]) ++ [s])) ++ [m s] := by
    simp
  have hl : (initialState n :: (l.flatMap (fun a => [a, m a]) ++ [s])).getLast? = some s := by
    first
      | simp
      | (rw [â† List.cons_append]; exact List.getLast?_concat ..)
      | (rw [â† List.cons_append]; simp [List.getLast?_append])
  refine âŸ¨?_, ?_âŸ©
  Â· rw [e, List.isChain_append]
    refine âŸ¨hc, List.isChain_singleton _, ?_âŸ©
    intro x hx y hy
    rw [hl] at hx
    simp at hx hy
    subst hx
    subst hy
    exact h1
  Â· rw [e, List.nodup_append_comm]
    exact List.nodup_cons.mpr âŸ¨hnot, hnâŸ©
lemma bob_wins (n : â„•) (m : GameString n â†’ GameString n)
    (hm : âˆ€ s : GameString n, s â‰  initialState n â†’
        isValidMove s (m s) âˆ§ m (m s) = s âˆ§ m s â‰  initialState n) :
    âˆ€ p : List (GameString n), HasWinningStrategy n p â†’
      âˆ€ l : List (GameString n), p = l.flatMap (fun a => [a, m a]) â†’ False := by
  intro p h
  induction h with
  | win p s hv hall ih =>
    intro l hl
    subst hl
    exact ih (m s) (extend_valid n m hm l s hv) (l ++ [s]) (by simp)

theorem putnam_2025_a3 (n : â„•) (hn : 1 â‰¤ n) :
    putnam_2025_a3_solution n â†” AliceHasWinningStrategy n := by
  constructor
  Â· intro h
    exact (h : False).elim
  Â· intro h
    obtain âŸ¨m, hmâŸ© := exists_pairing n
    exact (bob_wins n m hm [] h [] (by simp)).elim

#print axioms putnam_2025_a3
