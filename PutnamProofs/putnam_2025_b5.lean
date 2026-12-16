import Mathlib

open Finset BigOperators

def modInv (p : â„•) (k : â„•) : â„• := ZMod.val ((k : ZMod p)â»Â¹)

def descentCount (p : â„•) : â„• :=
  #{k âˆˆ Finset.Icc 1 (p - 2) | modInv p (k + 1) < modInv p k}

/--
Let $p$ be a prime number greater than 3. For each $k \in \{1, \ldots, p-1\}$,
let $I(k) \in \{1, 2, \ldots, p-1\}$ be such that $k \cdot I(k) \equiv 1 \pmod{p}$.
Prove that the number of integers $k \in \{1, \ldots, p-2\}$ such that
$I(k+1) < I(k)$ is greater than $p/4 - 1$.
-/
lemma descentCount_eq_card (p : â„•) (hp : p.Prime) (h3 : 3 < p) :
    descentCount p = #{y âˆˆ Icc 1 (p - 1) | p + 2 < y + modInv p y} := by
  haveI : Fact p.Prime := âŸ¨hpâŸ©
  haveI : NeZero p := âŸ¨hp.ne_zeroâŸ©
  have hne : âˆ€ k : â„•, 1 â‰¤ k â†’ k â‰¤ p - 1 â†’ (k : ZMod p) â‰  0 := by
    intro k h1 h2 h0
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h0
    have := Nat.le_of_dvd (by omega) h0
    omega
  have hlt : âˆ€ k, modInv p k < p := fun k => ZMod.val_lt _
  have hcast : âˆ€ k, ((modInv p k : â„•) : ZMod p) = (k : ZMod p)â»Â¹ :=
    fun k => ZMod.natCast_zmod_val _
  have hpos : âˆ€ k, 1 â‰¤ k â†’ k â‰¤ p - 1 â†’ 1 â‰¤ modInv p k := by
    intro k h1 h2
    by_contra h
    have h0 : modInv p k = 0 := by omega
    have h' : (k : ZMod p)â»Â¹ = 0 := by rw [â† hcast k, h0]; simp
    exact hne k h1 h2 (inv_eq_zero.mp h')
  have hinv : âˆ€ k, 1 â‰¤ k â†’ k â‰¤ p - 1 â†’ modInv p (modInv p k) = k := by
    intro k h1 h2
    have e : modInv p (modInv p k) = ZMod.val ((k : ZMod p)) := by
      show ZMod.val (((modInv p k : â„•) : ZMod p)â»Â¹) = _
      rw [hcast k, inv_inv]
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (show k < p by omega)]
  have hle : âˆ€ k, 1 â‰¤ k â†’ k â‰¤ p - 2 â†’ modInv p k â‰¤ p - 2 := by
    intro k h1 h2
    have hk : (k : ZMod p) â‰  0 := hne k h1 (by omega)
    by_contra hcon
    have hlt' := hlt k
    have heq : modInv p k + 1 = p := by omega
    have h0 : ((modInv p k + 1 : â„•) : ZMod p) = 0 := by
      rw [heq]; exact ZMod.natCast_self p
    rw [Nat.cast_add, hcast k, Nat.cast_one] at h0
    have hk1 : ((k+1 : â„•) : ZMod p) â‰  0 := hne (k+1) (by omega) (by omega)
    apply hk1
    push_cast
    have hmul : (k:ZMod p) * (k:ZMod p)â»Â¹ = 1 := mul_inv_cancelâ‚€ hk
    linear_combination (k:ZMod p) * h0 - hmul
  have modlem : âˆ€ s : â„•, 2 â‰¤ s â†’ s < 2 * p â†’ s % p = (p+1) % p â†’ s = p + 1 := by
    intro s h2 h3' h
    have hs1 : (p+1) % p = 1 := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (show 1 < p by omega)]
    rw [hs1] at h
    rcases lt_or_ge s p with hlt2 | hge
    Â· rw [Nat.mod_eq_of_lt hlt2] at h; omega
    Â· rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (show s - p < p by omega)] at h
      omega
  have key : âˆ€ k, 1 â‰¤ k â†’ k â‰¤ p - 2 â†’
      modInv p (modInv p k + 1) + modInv p (k+1) = p + 1 := by
    intro k h1 h2
    have hk : (k : ZMod p) â‰  0 := hne k h1 (by omega)
    have hk1 : ((k+1 : â„•) : ZMod p) â‰  0 := hne (k+1) (by omega) (by omega)
    have hu1 : (k : ZMod p) + 1 â‰  0 := by push_cast at hk1; exact hk1
    have hz1 : 1 â‰¤ modInv p (modInv p k + 1) :=
      hpos _ (by omega) (by have := hle k h1 h2; omega)
    have hb1 : 1 â‰¤ modInv p (k+1) := hpos _ (by omega) (by omega)
    have hzl := hlt (modInv p k + 1)
    have hbl := hlt (k+1)
    have hcastsum : ((modInv p (modInv p k + 1) + modInv p (k+1) : â„•) : ZMod p) = 1 := by
      simp only [Nat.cast_add, Nat.cast_one, hcast]
      have hmul : (k:ZMod p) * (k:ZMod p)â»Â¹ = 1 := mul_inv_cancelâ‚€ hk
      have e : (k:ZMod p)â»Â¹ + 1 = ((k:ZMod p) + 1) * (k:ZMod p)â»Â¹ := by
        linear_combination (-1 : ZMod p) * hmul
      rw [e, mul_inv, inv_inv]
      have hm : ((k:ZMod p) + 1)â»Â¹ * ((k:ZMod p) + 1) = 1 := inv_mul_cancelâ‚€ hu1
      linear_combination hm
    have hmod := (ZMod.natCast_eq_natCast_iff' (modInv p (modInv p k + 1) + modInv p (k+1)) (p+1) p).1
      (hcastsum.trans (by simp))
    exact modlem _ (by omega) (by omega) hmod
  have hm1 : ((p - 1 : â„•) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega : 1 â‰¤ p), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hlast : modInv p (p-1) = p-1 := by
    have h : ((modInv p (p-1) : â„•) : ZMod p) = ((p-1 : â„•) : ZMod p) := by
      rw [hcast, hm1, inv_neg, inv_one]
    have := (ZMod.natCast_eq_natCast_iff' _ _ p).1 h
    rwa [Nat.mod_eq_of_lt (hlt _), Nat.mod_eq_of_lt (by omega : p - 1 < p)] at this
  unfold descentCount
  refine Finset.card_nbij' (fun k => modInv p k + 1) (fun y => modInv p (y - 1)) ?_ ?_ ?_ ?_
  Â· intro k hk
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_Icc, Set.mem_setOf_eq,
      Finset.mem_coe] at hk âŠ¢
    obtain âŸ¨âŸ¨h1, h2âŸ©, hdâŸ© := hk
    have hk' := key k h1 h2
    have ha := hle k h1 h2
    refine âŸ¨âŸ¨by omega, by omegaâŸ©, by omegaâŸ©
  Â· intro y hy
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_Icc, Set.mem_setOf_eq,
      Finset.mem_coe] at hy âŠ¢
    obtain âŸ¨âŸ¨h1, h2âŸ©, hdâŸ© := hy
    have hy3 : 3 â‰¤ y := by have := hlt y; omega
    have ha1 : 1 â‰¤ y - 1 := by omega
    have ha2 : y - 1 â‰¤ p - 1 := by omega
    have hk1 : 1 â‰¤ modInv p (y-1) := hpos _ ha1 ha2
    have hkp := hlt (y-1)
    have hinvv := hinv (y-1) ha1 ha2
    have hk2 : modInv p (y-1) â‰¤ p - 2 := by
      by_contra hcon
      have hkeq : modInv p (y-1) = p - 1 := by omega
      rw [hkeq, hlast] at hinvv
      omega
    have hk := key (modInv p (y-1)) hk1 hk2
    rw [hinvv, Nat.sub_add_cancel (by omega : 1 â‰¤ y)] at hk
    refine âŸ¨âŸ¨hk1, hk2âŸ©, ?_âŸ©
    rw [hinvv]
    omega
  Â· intro k hk
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_Icc, Set.mem_setOf_eq,
      Finset.mem_coe] at hk
    obtain âŸ¨âŸ¨h1, h2âŸ©, hdâŸ© := hk
    show modInv p (modInv p k + 1 - 1) = k
    rw [Nat.add_sub_cancel]
    exact hinv k h1 (by omega)
  Â· intro y hy
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_Icc, Set.mem_setOf_eq,
      Finset.mem_coe] at hy
    obtain âŸ¨âŸ¨h1, h2âŸ©, hdâŸ© := hy
    have hy3 : 3 â‰¤ y := by have := hlt y; omega
    show modInv p (modInv p (y - 1)) + 1 = y
    rw [hinv (y-1) (by omega) (by omega)]
    omega

lemma card_large_eq_card_small (p : â„•) (hp : p.Prime) :
    #{y âˆˆ Icc 1 (p - 1) | p + 2 < y + modInv p y} =
      #{y âˆˆ Icc 1 (p - 1) | y + modInv p y < p - 2} := by
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  have key : âˆ€ y âˆˆ Icc 1 (p-1), modInv p (p - y) = p - modInv p y âˆ§ 0 < modInv p y âˆ§ modInv p y < p := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    have hy0 : (y : ZMod p) â‰  0 := by
      intro h
      rw [CharP.cast_eq_zero_iff (ZMod p) p y] at h
      have := Nat.le_of_dvd (by omega) h
      omega
    have hne : ((y : ZMod p))â»Â¹ â‰  0 := inv_ne_zero hy0
    have hcast : ((p - y : â„•) : ZMod p) = -(y : ZMod p) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]; ring
    unfold modInv
    refine âŸ¨?_, ?_, ZMod.val_lt _âŸ©
    Â· rw [hcast, inv_neg, ZMod.neg_val, if_neg hne]
    Â· exact Nat.pos_of_ne_zero (fun h => hne ((ZMod.val_eq_zero _).1 h))
  apply Finset.card_nbij' (fun y => p - y) (fun y => p - y)
  Â· intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hy âŠ¢
    obtain âŸ¨k1, k2, k3âŸ© := key y (Finset.mem_Icc.2 hy.1)
    rw [k1]
    omega
  Â· intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hy âŠ¢
    obtain âŸ¨k1, k2, k3âŸ© := key y (Finset.mem_Icc.2 hy.1)
    rw [k1]
    omega
  Â· intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hy
    show p - (p - y) = y
    omega
  Â· intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hy
    show p - (p - y) = y
    omega

lemma roots_bound_aux (p : â„•) [Fact p.Prime] (c : ZMod p) :
    #((Icc 1 (p-1)).filter (fun y : â„• => ((y:ZMod p))^2 - c*(y:ZMod p) + 1 = 0)) â‰¤ 2 := by
  obtain âŸ¨q, hqâŸ© : âˆƒ q : Polynomial (ZMod p),
      q = Polynomial.C 1 * Polynomial.X^2 + Polynomial.C (-c) * Polynomial.X + Polynomial.C 1 :=
    âŸ¨_, rflâŸ©
  have hdeg : q.natDegree = 2 := by
    rw [hq]; exact Polynomial.natDegree_quadratic (by simp)
  have hq0 : q â‰  0 := by
    intro h
    have : q.natDegree = 0 := by rw [h]; simp
    omega
  have hinj : Set.InjOn (fun y : â„• => (y : ZMod p)) (â†‘(Icc 1 (p-1)) : Set â„•) := by
    intro a ha b hb hab
    have ha' := mem_Icc.1 (Finset.mem_coe.1 ha)
    have hb' := mem_Icc.1 (Finset.mem_coe.1 hb)
    have h := (ZMod.natCast_eq_natCast_iff' a b p).1 hab
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact h
  set S := (Icc 1 (p-1)).filter (fun y : â„• => ((y:ZMod p))^2 - c*(y:ZMod p) + 1 = 0) with hS
  have hsub : (â†‘S : Set â„•) âŠ† â†‘(Icc 1 (p-1)) := by
    intro y hy
    exact Finset.mem_coe.2 (mem_filter.1 (Finset.mem_coe.1 hy)).1
  calc #S = #(S.image (fun y : â„• => (y : ZMod p))) :=
        (card_image_of_injOn (Set.InjOn.mono hsub hinj)).symm
    _ â‰¤ q.natDegree := by
        apply Polynomial.card_le_degree_of_subset_roots
        intro x hx
        rw [Finset.mem_val, mem_image] at hx
        obtain âŸ¨y, hy, rflâŸ© := hx
        rw [Polynomial.mem_roots hq0, Polynomial.IsRoot.def]
        have := (mem_filter.1 hy).2
        rw [hq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        linear_combination this
    _ = 2 := hdeg

lemma modInv_facts (p : â„•) [Fact p.Prime] (y : â„•) (hy : y âˆˆ Icc 1 (p-1)) :
    (y : ZMod p) â‰  0 âˆ§ (y : ZMod p) * ((modInv p y : â„•) : ZMod p) = 1 âˆ§
      1 â‰¤ modInv p y âˆ§ modInv p y â‰¤ p - 1 := by
  haveI : NeZero p := âŸ¨(Fact.out : p.Prime).ne_zeroâŸ©
  rw [mem_Icc] at hy
  have hy0 : (y : ZMod p) â‰  0 := by
    intro h
    have h1 := (ZMod.natCast_eq_zero_iff y p).1 h
    have h2 := Nat.le_of_dvd (by omega) h1
    omega
  have hz : ((modInv p y : â„•) : ZMod p) = (y:ZMod p)â»Â¹ := by
    unfold modInv; exact ZMod.natCast_zmod_val _
  refine âŸ¨hy0, ?_, ?_, ?_âŸ©
  Â· rw [hz]; exact mul_inv_cancelâ‚€ hy0
  Â· by_contra hlt
    have h0 : modInv p y = 0 := by omega
    have : ((y:ZMod p))â»Â¹ = 0 := by rw [â† hz, h0]; simp
    exact inv_ne_zero hy0 this
  Â· have : modInv p y < p := by unfold modInv; exact ZMod.val_lt _
    omega

lemma bound_s_aux (p : â„•) [Fact p.Prime] (s : â„•) :
    #{y âˆˆ Icc 1 (p-1) | y + modInv p y = s} â‰¤ 2 := by
  refine le_trans (card_le_card ?_) (roots_bound_aux p (s : ZMod p))
  intro y hy
  rw [mem_filter] at hy âŠ¢
  obtain âŸ¨hy1, hy2âŸ© := hy
  refine âŸ¨hy1, ?_âŸ©
  obtain âŸ¨_, hm, _, _âŸ© := modInv_facts p y hy1
  have hs : (s : ZMod p) = (y : ZMod p) + ((modInv p y : â„•) : ZMod p) := by
    rw [â† hy2, Nat.cast_add]
  rw [hs]
  linear_combination (-1 : ZMod p) * hm

lemma card_middle_le (p : â„•) (hp : p.Prime) :
    #{y âˆˆ Icc 1 (p - 1) | p - 2 â‰¤ y + modInv p y âˆ§ y + modInv p y â‰¤ p + 2} â‰¤ 6 := by
  haveI := Fact.mk hp
  haveI : NeZero p := âŸ¨hp.ne_zeroâŸ©
  by_cases hp7 : p â‰¤ 7
  Â· calc #{y âˆˆ Icc 1 (p - 1) | p - 2 â‰¤ y + modInv p y âˆ§ y + modInv p y â‰¤ p + 2}
        â‰¤ #(Icc 1 (p-1)) := card_le_card (filter_subset _ _)
      _ â‰¤ 6 := by rw [Nat.card_Icc]; omega
  Â· push_neg at hp7
    have hsub : {y âˆˆ Icc 1 (p - 1) | p - 2 â‰¤ y + modInv p y âˆ§ y + modInv p y â‰¤ p + 2} âŠ†
        ((Icc 1 (p-1)).filter (fun y => y + modInv p y = p - 1) âˆª
          (Icc 1 (p-1)).filter (fun y => y + modInv p y = p)) âˆª
          (Icc 1 (p-1)).filter (fun y => y + modInv p y = p + 1) := by
      intro y hy
      rw [mem_filter] at hy
      obtain âŸ¨hyI, h1, h2âŸ© := hy
      obtain âŸ¨hy0, hm, hz1, hz2âŸ© := modInv_facts p y hyI
      have hyI' := mem_Icc.1 hyI
      have hne1 : y + modInv p y â‰  p - 2 := by
        intro h
        have e1 : y + modInv p y + 2 = p := by omega
        have e0 : ((y + modInv p y + 2 : â„•) : ZMod p) = (p : ZMod p) := by rw [e1]
        push_cast at e0
        rw [ZMod.natCast_self] at e0
        have hsq : ((y:ZMod p) + 1)^2 = 0 := by
          linear_combination (y:ZMod p) * e0 - hm
        have h0 : (y:ZMod p) + 1 = 0 := (pow_eq_zero_iff two_ne_zero).1 hsq
        have h3 : ((y + 1 : â„•) : ZMod p) = 0 := by push_cast; exact h0
        have h4 := (ZMod.natCast_eq_zero_iff _ _).1 h3
        have h5 := Nat.le_of_dvd (by omega) h4
        omega
      have hne2 : y + modInv p y â‰  p + 2 := by
        intro h
        have e0 : ((y + modInv p y : â„•) : ZMod p) = ((p + 2 : â„•) : ZMod p) := by rw [h]
        push_cast at e0
        rw [ZMod.natCast_self, zero_add] at e0
        have hsq : ((y:ZMod p) - 1)^2 = 0 := by
          linear_combination (y:ZMod p) * e0 - hm
        have h0 : (y:ZMod p) - 1 = 0 := (pow_eq_zero_iff two_ne_zero).1 hsq
        have h3 : (y : ZMod p) = ((1:â„•) : ZMod p) := by
          rw [Nat.cast_one]; linear_combination h0
        have h4 := (ZMod.natCast_eq_natCast_iff' y 1 p).1 h3
        rw [Nat.mod_eq_of_lt (by omega : y < p), Nat.mod_eq_of_lt (by omega : 1 < p)] at h4
        omega
      have hc : y + modInv p y = p - 1 âˆ¨ y + modInv p y = p âˆ¨ y + modInv p y = p + 1 := by
        omega
      rw [mem_union, mem_union, mem_filter, mem_filter, mem_filter]
      rcases hc with h | h | h
      Â· exact Or.inl (Or.inl âŸ¨hyI, hâŸ©)
      Â· exact Or.inl (Or.inr âŸ¨hyI, hâŸ©)
      Â· exact Or.inr âŸ¨hyI, hâŸ©
    have h1 := card_le_card hsub
    have h2 := card_union_le
      ((Icc 1 (p-1)).filter (fun y => y + modInv p y = p - 1) âˆª
          (Icc 1 (p-1)).filter (fun y => y + modInv p y = p))
      ((Icc 1 (p-1)).filter (fun y => y + modInv p y = p + 1))
    have h3 := card_union_le
      ((Icc 1 (p-1)).filter (fun y => y + modInv p y = p - 1))
      ((Icc 1 (p-1)).filter (fun y => y + modInv p y = p))
    have b1 := bound_s_aux p (p - 1)
    have b2 := bound_s_aux p p
    have b3 := bound_s_aux p (p + 1)
    omega

lemma card_le_three (s : Finset â„•) (f : â„• â†’ â„•) (a b : â„•) :
    s.card â‰¤ #{x âˆˆ s | b < f x} + #{x âˆˆ s | f x < a} + #{x âˆˆ s | a â‰¤ f x âˆ§ f x â‰¤ b} := by
  have h : s âŠ† (s.filter (fun x => b < f x) âˆª s.filter (fun x => f x < a)) âˆª s.filter (fun x => a â‰¤ f x âˆ§ f x â‰¤ b) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h1 : b < f x
    Â· exact Or.inl (Or.inl âŸ¨hx, h1âŸ©)
    Â· by_cases h2 : f x < a
      Â· exact Or.inl (Or.inr âŸ¨hx, h2âŸ©)
      Â· exact Or.inr âŸ¨hx, by omega, by omegaâŸ©
  have h1 := Finset.card_le_card h
  have h2 := Finset.card_union_le (s.filter (fun x => b < f x) âˆª s.filter (fun x => f x < a)) (s.filter (fun x => a â‰¤ f x âˆ§ f x â‰¤ b))
  have h3 := Finset.card_union_le (s.filter (fun x => b < f x)) (s.filter (fun x => f x < a))
  omega

lemma descentCount_five : descentCount 5 = 1 := by
  have m2 : (2 : ZMod 5) * 3 = 1 := by decide
  have m3 : (3 : ZMod 5) * 2 = 1 := by decide
  have m4 : (4 : ZMod 5) * 4 = 1 := by decide
  haveI : Fact (Nat.Prime 5) := âŸ¨by norm_numâŸ©
  have h1 : modInv 5 1 = 1 := by
    unfold modInv
    rw [Nat.cast_one, inv_one]
    rfl
  have h2 : modInv 5 2 = 3 := by
    unfold modInv
    have : (2 : ZMod 5)â»Â¹ = 3 := inv_eq_of_mul_eq_one_right m2
    rw [Nat.cast_ofNat, this]
    rfl
  have h3 : modInv 5 3 = 2 := by
    unfold modInv
    have : (3 : ZMod 5)â»Â¹ = 2 := inv_eq_of_mul_eq_one_right m3
    rw [Nat.cast_ofNat, this]
    rfl
  have h4 : modInv 5 4 = 4 := by
    unfold modInv
    have : (4 : ZMod 5)â»Â¹ = 4 := inv_eq_of_mul_eq_one_right m4
    rw [Nat.cast_ofNat, this]
    rfl
  unfold descentCount
  have hI : Finset.Icc 1 (5 - 2) = {1, 2, 3} := by decide
  rw [hI]
  simp [Finset.filter_insert, h1, h2, h3, h4]

lemma descentCount_seven : descentCount 7 = 1 := by
  have inv : âˆ€ a b : ZMod 7, a * b = 1 â†’ aâ»Â¹ = b := by
    intro a b h
    haveI : Fact (Nat.Prime 7) := âŸ¨by norm_numâŸ©
    exact inv_eq_of_mul_eq_one_right h
  have v1 : modInv 7 1 = 1 := by
    have h : (1 : ZMod 7)â»Â¹ = 1 := inv _ _ (by rfl)
    unfold modInv; simp only [Nat.cast_one]; rw [h]; rfl
  have v2 : modInv 7 2 = 4 := by
    have h : (2 : ZMod 7)â»Â¹ = 4 := inv _ _ (by rfl)
    unfold modInv; simp only [Nat.cast_ofNat]; rw [h]; rfl
  have v3 : modInv 7 3 = 5 := by
    have h : (3 : ZMod 7)â»Â¹ = 5 := inv _ _ (by rfl)
    unfold modInv; simp only [Nat.cast_ofNat]; rw [h]; rfl
  have v4 : modInv 7 4 = 2 := by
    have h : (4 : ZMod 7)â»Â¹ = 2 := inv _ _ (by rfl)
    unfold modInv; simp only [Nat.cast_ofNat]; rw [h]; rfl
  have v5 : modInv 7 5 = 3 := by
    have h : (5 : ZMod 7)â»Â¹ = 3 := inv _ _ (by rfl)
    unfold modInv; simp only [Nat.cast_ofNat]; rw [h]; rfl
  have v6 : modInv 7 6 = 6 := by
    have h : (6 : ZMod 7)â»Â¹ = 6 := inv _ _ (by rfl)
    unfold modInv; simp only [Nat.cast_ofNat]; rw [h]; rfl
  unfold descentCount
  rw [show Finset.Icc 1 (7 - 2) = {1, 2, 3, 4, 5} by decide]
  simp [Finset.filter_insert, v1, v2, v3, v4, v5, v6]

theorem putnam_2025_b5
    (p : â„•)
    (hp_prime : p.Prime)
    (hp_gt : 3 < p) :
    (p : â„š) / 4 - 1 < descentCount p := by
  by_cases h : p â‰¤ 10
  Â· have hp57 : p = 5 âˆ¨ p = 7 := by
      interval_cases p <;> first | omega | exact absurd hp_prime (by norm_num)
    rcases hp57 with rfl | rfl
    Â· rw [descentCount_five]; norm_num
    Â· rw [descentCount_seven]; norm_num
  Â· push_neg at h
    have h1 := descentCount_eq_card p hp_prime hp_gt
    have h2 := card_large_eq_card_small p hp_prime
    have h3 := card_middle_le p hp_prime
    have h4 := card_le_three (Icc 1 (p - 1)) (fun y => y + modInv p y) (p - 2) (p + 2)
    beta_reduce at h4
    rw [Nat.card_Icc] at h4
    have key : p < 4 * descentCount p + 4 := by omega
    have : (p : â„š) < 4 * (descentCount p : â„š) + 4 := by exact_mod_cast key
    linarith

#print axioms putnam_2025_b5
