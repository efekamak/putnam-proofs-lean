import Mathlib

open Filter Topology

-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2021_a1_solution : â„• := 578
/--
A grasshopper starts at the origin in the coordinate plane and makes a sequence of hops.
Each hop has length $5$, and after each hop the grasshopper is at a point whose coordinates are both integers; thus, there are $12$ possible locations for the grasshopper after the first hop.
What is the smallest number of hops needed for the grasshopper to reach the point $(2021, 2021)$?
-/
lemma step_sum_le (p q : â„¤ Ã— â„¤) (h : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 25) :
    q.1 + q.2 â‰¤ p.1 + p.2 + 7 := by
  obtain âŸ¨p1, p2âŸ© := p
  obtain âŸ¨q1, q2âŸ© := q
  simp only at h âŠ¢
  by_contra hc
  push_neg at hc
  have h8 : 8 â‰¤ (q1 + q2) - (p1 + p2) := by omega
  have h64 : 64 â‰¤ ((q1 + q2) - (p1 + p2)) ^ 2 := by nlinarith
  nlinarith [sq_nonneg ((p1 - q1) - (p2 - q2))]
lemma sum_bound (l : List (â„¤ Ã— â„¤)) (p : â„¤ Ã— â„¤)
    (h : (p :: l).IsChain fun p q â†¦ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 25)
    (hl : l â‰  []) :
    l.getLast!.1 + l.getLast!.2 â‰¤ p.1 + p.2 + 7 * (l.length : â„¤) := by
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
      have hlen : ((a :: b :: t').length : â„¤) = ((b :: t').length : â„¤) + 1 := by
        simp
      rw [hlen]
      linarith
lemma chain_of_fun {Î± : Type*} (f : â„• â†’ Î±) (R : Î± â†’ Î± â†’ Prop) (n : â„•)
    (h : âˆ€ i, R (f i) (f (i + 1))) :
    ((List.range (n + 1)).map f).IsChain R := by
  have key : âˆ€ n a : â„•, ((List.range' a (n + 1)).map f).IsChain R := by
    intro n
    induction n with
    | zero =>
      intro a
      simp
    | succ n ih =>
      intro a
      have ih' := ih (a + 1)
      simp only [List.range'_succ, List.map_cons] at ih' âŠ¢
      first
        | exact List.isChain_cons_cons.mpr âŸ¨h a, ih'âŸ©
        | exact List.IsChain.cons_cons ih' (h a)
  rw [List.range_eq_range']
  exact key n 0
def hopPt (i : â„•) : â„¤ Ã— â„¤ :=
  if i = 0 then (0, 0)
  else if i = 1 then (5, 0)
  else if i % 2 = 0 then (5 + 7 * (((i - 2) / 2 : â„•) : â„¤), 5 + 7 * (((i - 2) / 2 : â„•) : â„¤))
  else (8 + 7 * (((i - 3) / 2 : â„•) : â„¤), 9 + 7 * (((i - 3) / 2 : â„•) : â„¤))

-- Consecutive points of the explicit path are at distance 5.
lemma hopPt_step (i : â„•) :
    ((hopPt i).1 - (hopPt (i + 1)).1) ^ 2 + ((hopPt i).2 - (hopPt (i + 1)).2) ^ 2 = 25 := by
  rcases Nat.lt_or_ge i 2 with h | h
  Â· interval_cases i <;> first | norm_num [hopPt] | decide
  Â· obtain âŸ¨k, hk | hkâŸ© : âˆƒ k, i = 2*k+2 âˆ¨ i = 2*k+3 := âŸ¨(i-2)/2, by omegaâŸ©
    Â· subst hk
      have e1 : (2*k+2-2)/2 = k := by omega
      have e2 : (2*k+2+1-3)/2 = k := by omega
      have h1 : hopPt (2*k+2) = (5+7*(k:â„¤), 5+7*(k:â„¤)) := by
        rw [hopPt, if_neg (by omega), if_neg (by omega), if_pos (by omega), e1]
      have h2 : hopPt (2*k+2+1) = (8+7*(k:â„¤), 9+7*(k:â„¤)) := by
        rw [hopPt, if_neg (by omega), if_neg (by omega), if_neg (by omega), e2]
      rw [h1, h2]
      dsimp only
      ring
    Â· subst hk
      have e1 : (2*k+3-3)/2 = k := by omega
      have e2 : (2*k+3+1-2)/2 = k+1 := by omega
      have h1 : hopPt (2*k+3) = (8+7*(k:â„¤), 9+7*(k:â„¤)) := by
        rw [hopPt, if_neg (by omega), if_neg (by omega), if_neg (by omega), e1]
      have h2 : hopPt (2*k+3+1) = (12+7*(k:â„¤), 12+7*(k:â„¤)) := by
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
    (P : List (â„¤ Ã— â„¤) â†’ Prop)
    (P_def : âˆ€ l, P l â†” l.IsChain fun p q â†¦ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 25) :
    IsLeast
      {k | âˆƒ l, P ((0, 0) :: l) âˆ§ l.getLast! = (2021, 2021) âˆ§ l.length = k}
      putnam_2021_a1_solution := by
  constructor
  Â· refine âŸ¨(List.range 578).map (fun i => hopPt (i + 1)), ?_, hopPt_last, by simpâŸ©
    rw [P_def]
    have h := chain_of_fun hopPt
      (fun p q â†¦ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 25) 578 hopPt_step
    have h0 : hopPt 0 = (0, 0) := by simp [hopPt]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, h0] at h
    exact h
  Â· rintro k âŸ¨l, hP, hlast, hlenâŸ©
    rw [P_def] at hP
    have hl : l â‰  [] := by
      rintro rfl
      simp [List.getLast!] at hlast
      first
        | exact absurd hlast (by decide)
        | simp [default, Prod.ext_iff] at hlast
    have hb := sum_bound l (0, 0) hP hl
    rw [hlast] at hb
    norm_num at hb
    show 578 â‰¤ k
    omega

#print axioms putnam_2021_a1
