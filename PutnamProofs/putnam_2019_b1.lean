import Mathlib

open Topology Filter

-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2019_b1_solution : â„• â†’ â„• := (fun n : â„• => 5 * n + 1)
/--
Denote by $\mathbb{Z}^2$ the set of all points $(x,y)$ in the plane with integer coordinates. For each integer $n \geq 0$, let $P_n$ be the subset of $\mathbb{Z}^2$ consisting of the point $(0,0)$ together with all points $(x,y)$ such that $x^2+y^2=2^k$ for some integer $k \leq n$. Determine, as a function of $n$, the number of four-point subsets of $P_n$ whose elements are the vertices of a square.
-/
def rot (v : Fin 2 â†’ â„¤) : Fin 2 â†’ â„¤ := ![-(v 1), v 0]

def d2 (p q : Fin 2 â†’ â„¤) : â„¤ := (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2

def isSq (S : Finset (Fin 2 â†’ â„¤)) : Prop :=
  âˆƒ a âˆˆ S, âˆƒ b âˆˆ S, a â‰  b âˆ§ S = {a, b, b + rot (b - a), a + rot (b - a)}

instance : DecidablePred isSq := fun S => by unfold isSq; infer_instance

def Pfin (n : â„•) : Finset (Fin 2 â†’ â„¤) :=
  (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(2:â„¤) ^ n) (2 ^ n)).filter
    (fun p : Fin 2 â†’ â„¤ => (p 0 = 0 âˆ§ p 1 = 0) âˆ¨ âˆƒ k : Fin (n + 1), p 0 ^ 2 + p 1 ^ 2 = (2:â„¤) ^ (k : â„•))

lemma mem_Pfin (n : â„•) (p : Fin 2 â†’ â„¤) :
    p âˆˆ Pfin n â†” ((p 0 = 0 âˆ§ p 1 = 0) âˆ¨ (âˆƒ k â‰¤ n, (p 0) ^ 2 + (p 1) ^ 2 = 2 ^ k)) := by
  unfold Pfin
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  Â· rintro âŸ¨_, h | âŸ¨k, hkâŸ©âŸ©
    Â· exact Or.inl h
    Â· exact Or.inr âŸ¨k, Nat.lt_succ_iff.mp k.isLt, hkâŸ©
  Â· intro h
    have hpos : (0:â„¤) â‰¤ 2 ^ n := by positivity
    refine âŸ¨?_, ?_âŸ©
    Â· rcases h with âŸ¨h0, h1âŸ© | âŸ¨k, hk, heâŸ©
      Â· intro i
        fin_cases i
        Â· simp [h0]
        Â· simp [h1]
      Â· have hle : (2:â„¤) ^ k â‰¤ 2 ^ n := pow_le_pow_rightâ‚€ (by norm_num) hk
        have key : âˆ€ x : â„¤, x ^ 2 â‰¤ 2 ^ n â†’ -(2:â„¤) ^ n â‰¤ x âˆ§ x â‰¤ 2 ^ n := by
          intro x hx
          have a := Int.le_self_sq x
          have b := Int.le_self_sq (-x)
          rw [neg_sq] at b
          constructor <;> linarith
        have s0 := sq_nonneg (p 0)
        have s1 := sq_nonneg (p 1)
        intro i
        fin_cases i
        Â· exact key (p 0) (by linarith)
        Â· exact key (p 1) (by linarith)
    Â· rcases h with h | âŸ¨k, hk, heâŸ©
      Â· exact Or.inl h
      Â· exact Or.inr âŸ¨âŸ¨k, Nat.lt_succ_of_le hkâŸ©, heâŸ©

lemma dist_eq_sqrt (pZtoR : (Fin 2 â†’ â„¤) â†’ EuclideanSpace â„ (Fin 2))
    (hpZtoR : âˆ€ p i, (pZtoR p) i = p i) (p q : Fin 2 â†’ â„¤) :
    dist (pZtoR p) (pZtoR q) = Real.sqrt ((d2 p q : â„¤) : â„) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp only [Fin.sum_univ_two, hpZtoR, Real.dist_eq, Real.norm_eq_abs, sq_abs, d2]
  all_goals push_cast
  all_goals ring_nf

lemma real_iff_int (pZtoR : (Fin 2 â†’ â„¤) â†’ EuclideanSpace â„ (Fin 2))
    (hpZtoR : âˆ€ p i, (pZtoR p) i = p i) (p4 : Fin 4 â†’ (Fin 2 â†’ â„¤)) :
    ((âˆƒ s > 0, âˆ€ i : Fin 4, dist (pZtoR (p4 i) : EuclideanSpace â„ (Fin 2)) (pZtoR (p4 (i + 1))) = s) âˆ§
      (dist (pZtoR (p4 0)) (pZtoR (p4 2)) = dist (pZtoR (p4 1)) (pZtoR (p4 3)))) â†”
    ((âˆƒ s : â„¤, s > 0 âˆ§ âˆ€ i : Fin 4, d2 (p4 i) (p4 (i + 1)) = s) âˆ§
      d2 (p4 0) (p4 2) = d2 (p4 1) (p4 3)) := by
  have h : âˆ€ p q, 0 â‰¤ d2 p q := by
    intro p q
    unfold d2
    positivity
  have inj : âˆ€ a b c e, Real.sqrt ((d2 a b : â„¤) : â„) = Real.sqrt ((d2 c e : â„¤) : â„) â†”
      d2 a b = d2 c e := by
    intro a b c e
    rw [Real.sqrt_inj (by exact_mod_cast h a b) (by exact_mod_cast h c e)]
    exact Int.cast_inj
  simp only [dist_eq_sqrt pZtoR hpZtoR, inj]
  constructor
  Â· rintro âŸ¨âŸ¨s, hs, HâŸ©, HdâŸ©
    refine âŸ¨âŸ¨d2 (p4 0) (p4 (0 + 1)), ?_, fun i => ?_âŸ©, HdâŸ©
    Â· rw [â† H 0] at hs
      have := Real.sqrt_pos.mp hs
      exact_mod_cast this
    Â· exact (inj _ _ _ _).mp ((H i).trans (H 0).symm)
  Â· rintro âŸ¨âŸ¨s, hs, HâŸ©, HdâŸ©
    exact âŸ¨âŸ¨Real.sqrt (s : â„), Real.sqrt_pos.mpr (by exact_mod_cast hs),
      fun i => by rw [H i]âŸ©, HdâŸ©

lemma sq_key (u0 u1 v0 v1 w0 w1 s : â„¤) (hs : s > 0) (hu : u0^2+u1^2 = s)
    (hv : v0^2+v1^2 = s) (hw : w0^2+w1^2 = s)
    (hsum : (u0+v0+w0)^2+(u1+v1+w1)^2 = s)
    (hd : (u0+v0)^2+(u1+v1)^2 = (v0+w0)^2+(v1+w1)^2)
    (hne : (u0+v0)^2+(u1+v1)^2 â‰  0) :
    ((v0 = -u1 âˆ§ v1 = u0) âˆ¨ (v0 = u1 âˆ§ v1 = -u0)) âˆ§ w0 = -u0 âˆ§ w1 = -u1 := by
  obtain âŸ¨t, htâŸ© : âˆƒ t, u0*v0+u1*v1 = t := âŸ¨_, rflâŸ©
  have h1 : w0*v0+w1*v1 = t := by nlinarith
  have h2 : u0*w0+u1*w1 = -s - 2*t := by nlinarith
  have hts : t + s â‰  0 := by
    intro h; apply hne; nlinarith
  obtain âŸ¨X, hXâŸ© : âˆƒ X, u0*v1 - u1*v0 = X := âŸ¨_, rflâŸ©
  obtain âŸ¨Y, hYâŸ© : âˆƒ Y, w0*v1 - w1*v0 = Y := âŸ¨_, rflâŸ©
  have hX2 : t^2 + X^2 = s^2 := by
    rw [â† ht, â† hX]; linear_combination (v0^2+v1^2) * hu + s * hv
  have hY2 : t^2 + Y^2 = s^2 := by
    rw [â† h1, â† hY]; linear_combination (v0^2+v1^2) * hw + s * hv
  have hXY : (X - Y) * (X + Y) = 0 := by linear_combination hX2 - hY2
  have ht0 : t = 0 := by
    rcases mul_eq_zero.1 hXY with h | h
    Â· exfalso
      have e1 : (u0 - w0) * v1 - (u1 - w1) * v0 = 0 := by linear_combination h + hX - hY
      have e2 : (u0 - w0) * v0 + (u1 - w1) * v1 = 0 := by linear_combination ht - h1
      have e3 : (u0 - w0) * s = 0 := by
        linear_combination v0 * e2 + v1 * e1 - (u0 - w0) * hv
      have e4 : (u1 - w1) * s = 0 := by
        linear_combination v1 * e2 - v0 * e1 - (u1 - w1) * hv
      have a0 : u0 = w0 := by
        rcases mul_eq_zero.1 e3 with h' | h' <;> omega
      have a1 : u1 = w1 := by
        rcases mul_eq_zero.1 e4 with h' | h' <;> omega
      have : u0*w0+u1*w1 = s := by
        rw [â† a0, â† a1]; linear_combination hu
      apply hts; linarith
    Â· have hid : (u0*w0+u1*w1) * (v0^2+v1^2) = (u0*v0+u1*v1)*(w0*v0+w1*v1)
          + (u0*v1 - u1*v0)*(w0*v1 - w1*v0) := by ring
      rw [h2, hv, ht, h1, hX, hY] at hid
      have hYX : Y = -X := by linarith
      subst hYX
      have : t * (t + s) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h' | h'
      Â· exact h'
      Â· exact absurd h' hts
  subst ht0
  have hX3 : (X - s) * (X + s) = 0 := by linear_combination hX2
  have i0 : v0 * s = -X * u1 := by linear_combination -v0*hu + u0*ht - u1*hX
  have i1 : v1 * s = X * u0 := by linear_combination -v1*hu + u1*ht + u0*hX
  have q : (u0+w0)^2 + (u1+w1)^2 = 0 := by nlinarith
  have q0 : (u0+w0)^2 = 0 := by nlinarith [sq_nonneg (u0+w0), sq_nonneg (u1+w1)]
  have q1 : (u1+w1)^2 = 0 := by nlinarith [sq_nonneg (u0+w0), sq_nonneg (u1+w1)]
  have z0 := (pow_eq_zero_iff two_ne_zero).1 q0
  have z1 := (pow_eq_zero_iff two_ne_zero).1 q1
  refine âŸ¨?_, by omega, by omegaâŸ©
  rcases mul_eq_zero.1 hX3 with h | h
  Â· have : X = s := by linarith
    rw [this] at i0 i1
    left; constructor
    Â· exact mul_right_cancelâ‚€ hs.ne' (by linear_combination i0)
    Â· exact mul_right_cancelâ‚€ hs.ne' (by linear_combination i1)
  Â· have : X = -s := by linarith
    rw [this] at i0 i1
    right; constructor
    Â· exact mul_right_cancelâ‚€ hs.ne' (by linear_combination i0)
    Â· exact mul_right_cancelâ‚€ hs.ne' (by linear_combination i1)

lemma int_iff_isSq (S : Finset (Fin 2 â†’ â„¤)) :
    (S.card = 4 âˆ§ âˆƒ p4 : Fin 4 â†’ (Fin 2 â†’ â„¤), Set.range p4 = S âˆ§
      ((âˆƒ s : â„¤, s > 0 âˆ§ âˆ€ i : Fin 4, d2 (p4 i) (p4 (i + 1)) = s) âˆ§
        d2 (p4 0) (p4 2) = d2 (p4 1) (p4 3))) â†” isSq S := by
  constructor
  Â· rintro âŸ¨hc, p4, hr, âŸ¨s, hs, hsideâŸ©, hdâŸ©
    have hinj : Function.Injective p4 := by
      have e : (Finset.univ.image p4) = S := by
        apply Finset.coe_injective; simp [hr]
      have : (Finset.univ.image p4).card = (Finset.univ : Finset (Fin 4)).card := by
        rw [e, hc]; simp
      have := Finset.card_image_iff.1 this
      intro x y h
      exact this (by simp) (by simp) h
    have hSmem : âˆ€ x, x âˆˆ S â†” x = p4 0 âˆ¨ x = p4 1 âˆ¨ x = p4 2 âˆ¨ x = p4 3 := by
      intro x
      rw [â† Finset.mem_coe, â† hr, Set.mem_range]
      constructor
      Â· rintro âŸ¨i, rflâŸ©
        fin_cases i <;> simp
      Â· rintro (rfl|rfl|rfl|rfl) <;> exact âŸ¨_, rflâŸ©
    have h0 : d2 (p4 0) (p4 1) = s := hside 0
    have h1 : d2 (p4 1) (p4 2) = s := hside 1
    have h2 : d2 (p4 2) (p4 3) = s := hside 2
    have h3 : d2 (p4 3) (p4 0) = s := hside 3
    unfold d2 at h0 h1 h2 h3 hd
    have K := sq_key (p4 1 0 - p4 0 0) (p4 1 1 - p4 0 1) (p4 2 0 - p4 1 0) (p4 2 1 - p4 1 1)
      (p4 3 0 - p4 2 0) (p4 3 1 - p4 2 1) s hs (by linear_combination h0)
      (by linear_combination h1) (by linear_combination h2) (by linear_combination h3)
      (by linear_combination hd) (by
        intro h
        have h' : (p4 2 0 - p4 0 0)^2 + (p4 2 1 - p4 0 1)^2 = 0 := by linear_combination h
        have q0 : (p4 2 0 - p4 0 0)^2 = 0 := by
          nlinarith [sq_nonneg (p4 2 0 - p4 0 0), sq_nonneg (p4 2 1 - p4 0 1)]
        have q1 : (p4 2 1 - p4 0 1)^2 = 0 := by
          nlinarith [sq_nonneg (p4 2 0 - p4 0 0), sq_nonneg (p4 2 1 - p4 0 1)]
        have z0 := (pow_eq_zero_iff two_ne_zero).1 q0
        have z1 := (pow_eq_zero_iff two_ne_zero).1 q1
        have : p4 2 = p4 0 := by
          ext i; fin_cases i <;> simp <;> omega
        exact absurd (hinj this) (by decide))
    obtain âŸ¨hv | hv, hw0, hw1âŸ© := K
    Â· have hc2 : p4 2 = p4 1 + rot (p4 1 - p4 0) := by
        ext i; fin_cases i <;> simp [rot] <;> omega
      have hd2 : p4 3 = p4 0 + rot (p4 1 - p4 0) := by
        ext i; fin_cases i <;> simp [rot] <;> omega
      refine âŸ¨p4 0, (hSmem _).2 (by simp), p4 1, (hSmem _).2 (by simp),
        hinj.ne (by decide), ?_âŸ©
      ext x
      rw [hSmem, â† hc2, â† hd2]
      simp
    Â· have hc2 : p4 2 = p4 1 + rot (p4 0 - p4 1) := by
        ext i; fin_cases i <;> simp [rot] <;> omega
      have hd2 : p4 3 = p4 0 + rot (p4 0 - p4 1) := by
        ext i; fin_cases i <;> simp [rot] <;> omega
      refine âŸ¨p4 1, (hSmem _).2 (by simp), p4 0, (hSmem _).2 (by simp),
        hinj.ne (by decide), ?_âŸ©
      ext x
      rw [hSmem, â† hc2, â† hd2]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
  Â· rintro âŸ¨a, ha, b, hb, hab, rflâŸ©
    have hne : Â¬ (b 0 - a 0 = 0 âˆ§ b 1 - a 1 = 0) := by
      rintro âŸ¨h0, h1âŸ©
      apply hab
      ext i; fin_cases i <;> simp <;> omega
    have r0 : âˆ€ v : Fin 2 â†’ â„¤, rot v 0 = -(v 1) := fun v => rfl
    have r1 : âˆ€ v : Fin 2 â†’ â„¤, rot v 1 = v 0 := fun v => rfl
    have c0 : (b + rot (b - a)) 0 = b 0 - (b 1 - a 1) := by
      simp only [Pi.add_apply, Pi.sub_apply, r0]; ring
    have c1 : (b + rot (b - a)) 1 = b 1 + (b 0 - a 0) := by
      simp only [Pi.add_apply, Pi.sub_apply, r1]
    have f0 : (a + rot (b - a)) 0 = a 0 - (b 1 - a 1) := by
      simp only [Pi.add_apply, Pi.sub_apply, r0]; ring
    have f1 : (a + rot (b - a)) 1 = a 1 + (b 0 - a 0) := by
      simp only [Pi.add_apply, Pi.sub_apply, r1]
    have n02 : a â‰  b + rot (b - a) := by
      intro h
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      rw [c0] at e0; rw [c1] at e1
      apply hne; constructor <;> omega
    have n03 : a â‰  a + rot (b - a) := by
      intro h
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      rw [f0] at e0; rw [f1] at e1
      apply hne; constructor <;> omega
    have n12 : b â‰  b + rot (b - a) := by
      intro h
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      rw [c0] at e0; rw [c1] at e1
      apply hne; constructor <;> omega
    have n13 : b â‰  a + rot (b - a) := by
      intro h
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      rw [f0] at e0; rw [f1] at e1
      apply hne; constructor <;> omega
    have n23 : b + rot (b - a) â‰  a + rot (b - a) := by
      intro h
      exact hab (add_right_cancel h).symm
    have hinj : Function.Injective (![a, b, b + rot (b - a), a + rot (b - a)]) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact (hab h).elim
        | exact (hab h.symm).elim
        | exact (n02 h).elim
        | exact (n02 h.symm).elim
        | exact (n03 h).elim
        | exact (n03 h.symm).elim
        | exact (n12 h).elim
        | exact (n12 h.symm).elim
        | exact (n13 h).elim
        | exact (n13 h.symm).elim
        | exact (n23 h).elim
        | exact (n23 h.symm).elim
    have hrange : Set.range (![a, b, b + rot (b - a), a + rot (b - a)])
        = (({a, b, b + rot (b - a), a + rot (b - a)} : Finset (Fin 2 â†’ â„¤)) : Set (Fin 2 â†’ â„¤)) := by
      ext x
      simp only [Set.mem_range, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      Â· rintro âŸ¨i, rflâŸ©
        fin_cases i <;> simp
      Â· rintro (rfl|rfl|rfl|rfl)
        exacts [âŸ¨0, rflâŸ©, âŸ¨1, rflâŸ©, âŸ¨2, rflâŸ©, âŸ¨3, rflâŸ©]
    have himg : ({a, b, b + rot (b - a), a + rot (b - a)} : Finset (Fin 2 â†’ â„¤))
        = Finset.univ.image (![a, b, b + rot (b - a), a + rot (b - a)]) := by
      apply Finset.coe_injective
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hrange]
    have q1 : d2 b (b + rot (b - a)) = d2 a b := by
      unfold d2; rw [c0, c1]; ring
    have q2 : d2 (b + rot (b - a)) (a + rot (b - a)) = d2 a b := by
      unfold d2; rw [c0, c1, f0, f1]; ring
    have q3 : d2 (a + rot (b - a)) a = d2 a b := by
      unfold d2; rw [f0, f1]; ring
    have qd : d2 a (b + rot (b - a)) = d2 b (a + rot (b - a)) := by
      unfold d2; rw [c0, c1, f0, f1]; ring
    have hpos : d2 a b > 0 := by
      unfold d2
      by_contra hh
      apply hne
      have s0 : (a 0 - b 0)^2 = 0 := by
        nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 1 - b 1)]
      have s1 : (a 1 - b 1)^2 = 0 := by
        nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 1 - b 1)]
      have z0 := (pow_eq_zero_iff two_ne_zero).1 s0
      have z1 := (pow_eq_zero_iff two_ne_zero).1 s1
      constructor <;> omega
    refine âŸ¨?_, _, hrange, âŸ¨d2 a b, hpos, ?_âŸ©, qdâŸ©
    Â· rw [himg, Finset.card_image_of_injective _ hinj]
      simp
    Â· intro i
      fin_cases i
      exacts [rfl, q1, q2, q3]

lemma count_zero : ((Pfin 0).powerset.filter isSq).card = 1 := by decide

def nf (p : Fin 2 â†’ â„¤) : â„¤ := p 0 ^ 2 + p 1 ^ 2

def SqF (a v : Fin 2 â†’ â„¤) : Finset (Fin 2 â†’ â„¤) := {a, a + v, a + v + rot v, a + rot v}

lemma vec_eq (p q : Fin 2 â†’ â„¤) : p = q â†” p 0 = q 0 âˆ§ p 1 = q 1 :=
  âŸ¨fun h => by simp [h], fun h => funext (Fin.forall_fin_two.2 h)âŸ©

lemma rot0 (v : Fin 2 â†’ â„¤) : rot v 0 = -(v 1) := rfl
lemma rot1 (v : Fin 2 â†’ â„¤) : rot v 1 = v 0 := rfl

lemma rot_rot (v : Fin 2 â†’ â„¤) : rot (rot v) = -v := by
  rw [vec_eq]; simp [rot0, rot1]

lemma rot_neg (v : Fin 2 â†’ â„¤) : rot (-v) = -rot v := by
  rw [vec_eq]; simp [rot0, rot1]

lemma rot_add (v w : Fin 2 â†’ â„¤) : rot (v + w) = rot v + rot w := by
  rw [vec_eq]; constructor <;> simp [rot0, rot1] <;> ring

def R (e : Fin 2 â†’ â„¤) : Finset (Fin 2 â†’ â„¤) := {e, rot e, -e, -rot e}

lemma R_rot (e : Fin 2 â†’ â„¤) : R (rot e) = R e := by
  unfold R
  rw [rot_rot, neg_neg]
  ext t
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

lemma R_neg (e : Fin 2 â†’ â„¤) : R (-e) = R e := by
  rw [â† rot_rot e, R_rot, R_rot]

lemma R_negrot (e : Fin 2 â†’ â„¤) : R (-rot e) = R e := by
  rw [â† rot_neg, R_rot, R_neg]

lemma rot_ne {v : Fin 2 â†’ â„¤} (h : v â‰  0) : rot v â‰  0 := by
  intro h'
  apply h
  rw [vec_eq] at h' âŠ¢
  simp only [rot0, rot1, Pi.zero_apply] at h' âŠ¢
  omega

lemma nf_rot (v : Fin 2 â†’ â„¤) : nf (rot v) = nf v := by
  simp only [nf, rot0, rot1]; ring

lemma nf_neg (v : Fin 2 â†’ â„¤) : nf (-v) = nf v := by
  simp only [nf, Pi.neg_apply]; ring

lemma nf_zero : nf 0 = 0 := by simp [nf]

lemma nf_eq_zero {v : Fin 2 â†’ â„¤} (h : nf v = 0) : v = 0 := by
  unfold nf at h
  have h0 : v 0 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h1 : v 1 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  rw [vec_eq]
  exact âŸ¨by simpa using h0, by simpa using h1âŸ©

lemma memP (n : â„•) (q : Fin 2 â†’ â„¤) : q âˆˆ Pfin n â†” q = 0 âˆ¨ âˆƒ k â‰¤ n, nf q = 2 ^ k := by
  simp only [mem_Pfin, vec_eq q 0, nf, Pi.zero_apply]

lemma key (k : â„•) : âˆƒ x y : â„¤, x ^ 2 + y ^ 2 = 2 ^ k âˆ§ âˆ€ s t : â„¤, s ^ 2 + t ^ 2 = 2 ^ k â†’
    (s = x âˆ§ t = y) âˆ¨ (s = -y âˆ§ t = x) âˆ¨ (s = -x âˆ§ t = -y) âˆ¨ (s = y âˆ§ t = -x) := by
  induction k with
  | zero =>
    refine âŸ¨1, 0, by norm_num, ?_âŸ©
    intro s t h
    simp only [pow_zero] at h
    have a1 : -1 â‰¤ s := by nlinarith [sq_nonneg t]
    have a2 : s â‰¤ 1 := by nlinarith [sq_nonneg t]
    have a3 : -1 â‰¤ t := by nlinarith [sq_nonneg s]
    have a4 : t â‰¤ 1 := by nlinarith [sq_nonneg s]
    interval_cases s <;> interval_cases t <;> simp_all
  | succ k ih =>
    obtain âŸ¨x, y, hxy, huâŸ© := ih
    refine âŸ¨x - y, x + y, by rw [pow_succ (2:â„¤), â† hxy]; ring, ?_âŸ©
    intro s t h
    have hev : Even (s ^ 2 + t ^ 2) := by
      rw [h, pow_succ (2:â„¤)]; exact even_two.mul_left _
    have hst : Even (s + t) := by
      simpa [Int.even_add, Int.even_pow] using hev
    obtain âŸ¨q, hqâŸ© := hst
    obtain âŸ¨r, hrâŸ© : âˆƒ r, r = t - q := âŸ¨_, rflâŸ©
    have hs : s = q - r := by omega
    have ht : t = q + r := by omega
    subst hs ht
    have hid : (q - r) ^ 2 + (q + r) ^ 2 = 2 * (q ^ 2 + r ^ 2) := by ring
    have := hu q r (by
      rw [pow_succ (2:â„¤)] at h
      linarith)
    omega

lemma uniq (k : â„•) (p q : Fin 2 â†’ â„¤) (hp : nf p = 2 ^ k) (hq : nf q = 2 ^ k) :
    q = p âˆ¨ q = rot p âˆ¨ q = -p âˆ¨ q = -rot p := by
  obtain âŸ¨x, y, _, huâŸ© := key k
  have h1 := hu _ _ hp
  have h2 := hu _ _ hq
  simp only [vec_eq, rot0, rot1, Pi.neg_apply]
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> omega

lemma dich {n : â„•} {q : Fin 2 â†’ â„¤} (h : q âˆˆ Pfin (n + 1)) :
    nf q = 2 ^ (n + 1) âˆ¨ nf q â‰¤ 2 ^ n := by
  rcases (memP _ _).1 h with h0 | âŸ¨k, hk, hk'âŸ©
  Â· right; rw [h0, nf_zero]; positivity
  Â· rcases Nat.lt_or_ge n k with h1 | h1
    Â· left
      have : k = n + 1 := by omega
      rw [hk', this]
    Â· right; rw [hk']; exact pow_le_pow_rightâ‚€ (by norm_num) h1

lemma notP {n : â„•} {q : Fin 2 â†’ â„¤} (h : nf q = 2 ^ (n + 1)) : q âˆ‰ Pfin n := by
  intro hq
  have hpos : (0:â„¤) < 2 ^ n := by positivity
  rw [pow_succ (2:â„¤)] at h
  rcases (memP _ _).1 hq with h0 | âŸ¨k, hk, hk'âŸ©
  Â· rw [h0, nf_zero] at h; omega
  Â· have : (2:â„¤) ^ k â‰¤ 2 ^ n := pow_le_pow_rightâ‚€ (by norm_num) hk
    omega

lemma cyc (a v : Fin 2 â†’ â„¤) : SqF a v = SqF (a + v) (rot v) := by
  have h1 : a + v + rot v + rot (rot v) = a + rot v := by rw [rot_rot]; abel
  have h2 : a + v + rot (rot v) = a := by rw [rot_rot]; abel
  simp only [SqF, h1, h2]
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

lemma recenter {a v p : Fin 2 â†’ â„¤} (hp : p âˆˆ SqF a v) (hv : v â‰  0) :
    âˆƒ w, w â‰  0 âˆ§ SqF a v = SqF p w := by
  simp only [SqF, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  Â· exact âŸ¨v, hv, rflâŸ©
  Â· exact âŸ¨rot v, rot_ne hv, cyc a vâŸ©
  Â· exact âŸ¨rot (rot v), rot_ne (rot_ne hv), (cyc a v).trans (cyc _ _)âŸ©
  Â· refine âŸ¨rot (rot (rot v)), rot_ne (rot_ne (rot_ne hv)), ?_âŸ©
    have h1 : a + v + rot v + rot (rot v) = a + rot v := by rw [rot_rot]; abel
    rw [â† h1]
    exact ((cyc a v).trans (cyc _ _)).trans (cyc _ _)

lemma to_SqF {S : Finset (Fin 2 â†’ â„¤)} (h : isSq S) : âˆƒ a v, v â‰  0 âˆ§ S = SqF a v := by
  obtain âŸ¨a, _, b, _, hab, hâŸ© := h
  refine âŸ¨a, b - a, sub_ne_zero.2 hab.symm, ?_âŸ©
  rw [SqF, add_sub_cancel]; exact h

lemma of_SqF {a v : Fin 2 â†’ â„¤} (hv : v â‰  0) : isSq (SqF a v) := by
  refine âŸ¨a, by simp [SqF], a + v, by simp [SqF], fun h => hv (by simpa using h.symm), ?_âŸ©
  rw [add_sub_cancel_left]; rfl

lemma core (n : â„•) (a v : Fin 2 â†’ â„¤) (hv : v â‰  0) (ha : nf a = 2 ^ (n + 1))
    (hsub : SqF a v âŠ† Pfin (n + 1)) :
    SqF a v = {a, rot a, -a, -rot a} âˆ¨ a + v + rot v = 0 := by
  have hb := dich (hsub (show a + v âˆˆ SqF a v by simp [SqF]))
  have hc := dich (hsub (show a + v + rot v âˆˆ SqF a v by simp [SqF]))
  have hd := dich (hsub (show a + rot v âˆˆ SqF a v by simp [SqF]))
  have flag : nf a + nf (a + v + rot v) = nf (a + v) + nf (a + rot v) := by
    simp only [nf, Pi.add_apply, rot0, rot1]; ring
  have hpos : (0:â„¤) < 2 ^ n := by positivity
  have hM : (2:â„¤) ^ (n + 1) = 2 ^ n * 2 := pow_succ _ _
  have sq : âˆ€ w, w = rot a - a â†’ SqF a w = {a, rot a, -a, -rot a} := by
    intro w hw
    subst hw
    have e1 : a + (rot a - a) = rot a := by abel
    have e2 : rot (rot a - a) = -a - rot a := by
      rw [sub_eq_add_neg, rot_add, rot_rot, rot_neg]; abel
    have e3 : rot a + (-a - rot a) = -a := by abel
    have e4 : a + (-a - rot a) = -rot a := by abel
    rw [SqF, e1, e2, e3, e4]
  rcases hb with hb | hb
  Â· left
    apply sq
    rcases uniq _ _ _ ha hb with h | h | h | h
    Â· exact absurd (by simpa using h) hv
    Â· rw [â† h]; abel
    Â· exfalso
      have : nf (a + v + rot v) = 5 * nf a := by
        have : v = -a - a := by rw [â† h]; abel
        subst this
        simp only [nf, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, rot0, rot1]; ring
      omega
    Â· exfalso
      have : nf (a + rot v) = 5 * nf a := by
        have : v = -rot a - a := by rw [â† h]; abel
        subst this
        simp only [nf, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, rot0, rot1]; ring
      omega
  Â· rcases hd with hd | hd
    Â· left
      apply sq
      rcases uniq _ _ _ ha hd with h | h | h | h
      Â· exfalso
        have : rot v = 0 := by simpa using h
        exact rot_ne hv this
      Â· exfalso
        have : nf (a + v) = 5 * nf a := by
          have h0 := congrFun h 0
          have h1 := congrFun h 1
          simp only [Pi.add_apply, rot0, rot1] at h0 h1
          have e0 : v 0 = a 0 - a 1 := by omega
          have e1 : v 1 = a 0 + a 1 := by omega
          simp only [nf, Pi.add_apply, e0, e1]; ring
        omega
      Â· exfalso
        have : nf (a + v) = 5 * nf a := by
          have h0 := congrFun h 0
          have h1 := congrFun h 1
          simp only [Pi.add_apply, Pi.neg_apply, rot0, rot1] at h0 h1
          have e0 : v 0 = -2 * a 1 := by omega
          have e1 : v 1 = 2 * a 0 := by omega
          simp only [nf, Pi.add_apply, e0, e1]; ring
        omega
      Â· rw [vec_eq] at h âŠ¢
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, rot0, rot1] at h âŠ¢
        omega
    Â· right
      apply nf_eq_zero
      have : 0 â‰¤ nf (a + v + rot v) := by unfold nf; positivity
      omega

lemma opp {a v w : Fin 2 â†’ â„¤} (h : a + v + rot v = 0) (ha : a = w + rot w) : v = -w := by
  subst ha
  rw [vec_eq] at h âŠ¢
  simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, rot0, rot1] at h âŠ¢
  omega

lemma memT {n : â„•} {a v p : Fin 2 â†’ â„¤} (h : a + v + rot v = 0) (hv : nf v = 2 ^ n)
    (hp : p âˆˆ SqF a v) (hpM : nf p = 2 ^ (n + 1)) : p = a := by
  have hpos : (0:â„¤) < 2 ^ n := by positivity
  rw [pow_succ (2:â„¤)] at hpM
  simp only [SqF, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  Â· rfl
  Â· exfalso
    rw [eq_neg_of_add_eq_zero_left h, nf_neg, nf_rot] at hpM
    omega
  Â· exfalso
    rw [h, nf_zero] at hpM
    omega
  Â· exfalso
    have : a + rot v = -v := by
      apply eq_neg_of_add_eq_zero_left
      rw [â† h]; abel
    rw [this, nf_neg] at hpM
    omega

lemma subT {n : â„•} {a v : Fin 2 â†’ â„¤} (h : a + v + rot v = 0) (hv : nf v = 2 ^ n)
    (ha : nf a = 2 ^ (n + 1)) : SqF a v âŠ† Pfin (n + 1) := by
  intro p hp
  rw [memP]
  simp only [SqF, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  Â· exact Or.inr âŸ¨n + 1, le_rfl, haâŸ©
  Â· exact Or.inr âŸ¨n, by omega, by rw [eq_neg_of_add_eq_zero_left h, nf_neg, nf_rot, hv]âŸ©
  Â· exact Or.inl h
  Â· have : a + rot v = -v := by
      apply eq_neg_of_add_eq_zero_left
      rw [â† h]; abel
    exact Or.inr âŸ¨n, by omega, by rw [this, nf_neg, hv]âŸ©

set_option maxHeartbeats 2000000 in

lemma count_succ (n : â„•) :
    ((Pfin (n + 1)).powerset.filter isSq).card = ((Pfin n).powerset.filter isSq).card + 5 := by
  obtain âŸ¨x, y, hxy, _âŸ© := key n
  obtain âŸ¨u, huâŸ© : âˆƒ u : Fin 2 â†’ â„¤, nf u = 2 ^ n := âŸ¨![x, y], by simpa [nf] using hxyâŸ©
  have he : nf (u + rot u) = 2 ^ (n + 1) := by
    rw [pow_succ (2:â„¤), â† hu]
    simp only [nf, Pi.add_apply, rot0, rot1]; ring
  generalize hE : u + rot u = e at he
  have hpos : (0:â„¤) < 2 ^ n := by positivity
  have hune : u â‰  0 := by
    intro h; rw [h, nf_zero] at hu; omega
  have hene : e â‰  0 := by
    intro h; rw [h, nf_zero, pow_succ (2:â„¤)] at he; omega
  have w1 : e = u + rot u := hE.symm
  have w2 : rot e = rot u + rot (rot u) := by rw [w1, rot_add]
  have w3 : -e = -u + rot (-u) := by rw [w1, rot_neg]; abel
  have w4 : -rot e = -rot u + rot (-rot u) := by rw [w2, rot_neg]; abel
  have z : âˆ€ a w : Fin 2 â†’ â„¤, a = w + rot w â†’ a + -w + rot (-w) = 0 := by
    intro a w h; rw [h, rot_neg]; abel
  have n1 : nf (-u) = 2 ^ n := by rw [nf_neg, hu]
  have n2 : nf (-rot u) = 2 ^ n := by rw [nf_neg, nf_rot, hu]
  have n3 : nf (- -u) = 2 ^ n := by rw [nf_neg, nf_neg, hu]
  have n4 : nf (- -rot u) = 2 ^ n := by rw [nf_neg, nf_neg, nf_rot, hu]
  have m2 : nf (rot e) = 2 ^ (n + 1) := by rw [nf_rot, he]
  have m3 : nf (-e) = 2 ^ (n + 1) := by rw [nf_neg, he]
  have m4 : nf (-rot e) = 2 ^ (n + 1) := by rw [nf_neg, nf_rot, he]
  have hne : Â¬ (e 0 = 0 âˆ§ e 1 = 0) := fun h => hene ((vec_eq _ _).2 h)
  have d12 : e â‰  rot e := by
    rw [Ne, vec_eq]; simp only [rot0, rot1]; omega
  have d13 : e â‰  -e := by
    rw [Ne, vec_eq]; simp only [Pi.neg_apply]; omega
  have d14 : e â‰  -rot e := by
    rw [Ne, vec_eq]; simp only [Pi.neg_apply, rot0, rot1]; omega
  have d23 : rot e â‰  -e := by
    rw [Ne, vec_eq]; simp only [Pi.neg_apply, rot0, rot1]; omega
  have d24 : rot e â‰  -rot e := by
    rw [Ne, vec_eq]; simp only [Pi.neg_apply, rot0, rot1]; omega
  have d34 : -e â‰  -rot e := by
    rw [Ne, vec_eq]; simp only [Pi.neg_apply, rot0, rot1]; omega
  have ne1 : âˆ€ {a b v v' : Fin 2 â†’ â„¤}, a â‰  b â†’ nf a = 2 ^ (n + 1) â†’ b + v' + rot v' = 0 â†’
      nf v' = 2 ^ n â†’ SqF a v â‰  SqF b v' := by
    intro a b v v' hab ha hb hv' heq
    have hm : a âˆˆ SqF b v' := by
      rw [â† heq]; simp [SqF]
    exact hab (memT hb hv' hm ha)
  obtain âŸ¨N, hNdefâŸ© : âˆƒ N : Finset (Fin 2 â†’ â„¤), N = {e, rot e, -e, -rot e} := âŸ¨_, rflâŸ©
  obtain âŸ¨Q, hQdefâŸ© : âˆƒ Q : Finset (Finset (Fin 2 â†’ â„¤)), Q =
    {SqF e (-u), SqF (rot e) (-rot u), SqF (-e) (- -u), SqF (-rot e) (- -rot u)} := âŸ¨_, rflâŸ©
  have hN : N = SqF e (rot e - e) := by
    have e1 : e + (rot e - e) = rot e := by abel
    have e2 : rot (rot e - e) = -e - rot e := by
      rw [sub_eq_add_neg, rot_add, rot_rot, rot_neg]; abel
    have e3 : rot e + (-e - rot e) = -e := by abel
    have e4 : e + (-e - rot e) = -rot e := by abel
    rw [hNdef, SqF, e1, e2, e3, e4]
  have hNsub : N âŠ† Pfin (n + 1) := by
    intro p hp
    simp only [hNdef, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [memP]
    right
    refine âŸ¨n + 1, le_rfl, ?_âŸ©
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have hset : (Pfin (n + 1)).powerset.filter isSq
      = (Pfin n).powerset.filter isSq âˆª insert N Q := by
    ext S
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powerset]
    constructor
    Â· rintro âŸ¨hS, hsqâŸ©
      by_cases h : S âŠ† Pfin n
      Â· left; exact âŸ¨h, hsqâŸ©
      Â· right
        obtain âŸ¨p, hp, hpnâŸ© := Finset.not_subset.1 h
        have hpM : nf p = 2 ^ (n + 1) := by
          rcases (memP _ _).1 (hS hp) with h0 | âŸ¨k, hk, hk'âŸ©
          Â· exact absurd ((memP _ _).2 (Or.inl h0)) hpn
          Â· rcases Nat.lt_or_ge n k with h1 | h1
            Â· have : k = n + 1 := by omega
              rw [hk', this]
            Â· exact absurd ((memP _ _).2 (Or.inr âŸ¨k, h1, hk'âŸ©)) hpn
        obtain âŸ¨a0, v0, hv0, rflâŸ© := to_SqF hsq
        obtain âŸ¨v, hv, heqâŸ© := recenter hp hv0
        rw [heq] at hS âŠ¢
        have hpN := uniq _ _ _ he hpM
        rcases core n p v hv hpM hS with h1 | h1
        Â· rw [h1, Finset.mem_insert]
          left
          rw [hNdef]
          have hR : R p = R e := by
            rcases hpN with h' | h' | h' | h'
            Â· rw [h']
            Â· rw [h', R_rot]
            Â· rw [h', R_neg]
            Â· rw [h', R_negrot]
          exact hR
        Â· apply Finset.mem_insert_of_mem
          simp only [hQdef, Finset.mem_insert, Finset.mem_singleton]
          rcases hpN with rfl | rfl | rfl | rfl
          Â· left; rw [opp h1 w1]
          Â· right; left; rw [opp h1 w2]
          Â· right; right; left; rw [opp h1 w3]
          Â· right; right; right; rw [opp h1 w4]
    Â· rintro (âŸ¨hS, hsqâŸ© | hS)
      Â· refine âŸ¨fun q hq => ?_, hsqâŸ©
        rcases (memP _ _).1 (hS hq) with h0 | âŸ¨k, hk, hk'âŸ©
        Â· exact (memP _ _).2 (Or.inl h0)
        Â· exact (memP _ _).2 (Or.inr âŸ¨k, by omega, hk'âŸ©)
      Â· simp only [hQdef, Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl | rfl
        Â· refine âŸ¨hNsub, ?_âŸ©
          rw [hN]
          exact of_SqF (sub_ne_zero.2 d12.symm)
        Â· exact âŸ¨subT (z _ _ w1) n1 he, of_SqF (neg_ne_zero.2 hune)âŸ©
        Â· exact âŸ¨subT (z _ _ w2) n2 m2, of_SqF (neg_ne_zero.2 (rot_ne hune))âŸ©
        Â· exact âŸ¨subT (z _ _ w3) n3 m3, of_SqF (neg_ne_zero.2 (neg_ne_zero.2 hune))âŸ©
        Â· exact âŸ¨subT (z _ _ w4) n4 m4, of_SqF (neg_ne_zero.2 (neg_ne_zero.2 (rot_ne hune)))âŸ©
  have h0N : (0 : Fin 2 â†’ â„¤) âˆ‰ N := by
    intro h
    simp only [hNdef, Finset.mem_insert, Finset.mem_singleton] at h
    have hpos' : (0:â„¤) < 2 ^ (n + 1) := by positivity
    rcases h with h | h | h | h
    Â· rw [â† h, nf_zero] at he; omega
    Â· rw [â† h, nf_zero] at m2; omega
    Â· rw [â† h, nf_zero] at m3; omega
    Â· rw [â† h, nf_zero] at m4; omega
  have h0 : âˆ€ a w : Fin 2 â†’ â„¤, a = w + rot w â†’ N â‰  SqF a (-w) := by
    intro a w h heq
    apply h0N
    rw [heq]
    simp only [SqF, Finset.mem_insert, Finset.mem_singleton]
    right; right; left
    exact (z a w h).symm
  have hcard : (insert N Q).card = 5 := by
    have c1 : N âˆ‰ Q := by
      simp only [hQdef, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact âŸ¨h0 _ _ w1, h0 _ _ w2, h0 _ _ w3, h0 _ _ w4âŸ©
    have q3 : SqF (-e) (- -u) âˆ‰ ({SqF (-rot e) (- -rot u)} : Finset _) := by
      rw [Finset.mem_singleton]
      exact ne1 d34 m3 (z _ _ w4) n4
    have q2 : SqF (rot e) (-rot u) âˆ‰
        ({SqF (-e) (- -u), SqF (-rot e) (- -rot u)} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact âŸ¨ne1 d23 m2 (z _ _ w3) n3, ne1 d24 m2 (z _ _ w4) n4âŸ©
    have q1 : SqF e (-u) âˆ‰
        ({SqF (rot e) (-rot u), SqF (-e) (- -u), SqF (-rot e) (- -rot u)} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact âŸ¨ne1 d12 he (z _ _ w2) n2, ne1 d13 he (z _ _ w3) n3, ne1 d14 he (z _ _ w4) n4âŸ©
    rw [Finset.card_insert_of_notMem c1, hQdef, Finset.card_insert_of_notMem q1,
      Finset.card_insert_of_notMem q2, Finset.card_insert_of_notMem q3, Finset.card_singleton]
  have hdisj : Disjoint ((Pfin n).powerset.filter isSq) (insert N Q) := by
    rw [Finset.disjoint_left]
    intro S hS hS'
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    simp only [hQdef, Finset.mem_insert, Finset.mem_singleton] at hS'
    rcases hS' with rfl | rfl | rfl | rfl | rfl
    Â· exact notP he (hS.1 (by simp [hNdef]))
    Â· exact notP he (hS.1 (by simp [SqF]))
    Â· exact notP m2 (hS.1 (by simp [SqF]))
    Â· exact notP m3 (hS.1 (by simp [SqF]))
    Â· exact notP m4 (hS.1 (by simp [SqF]))
  rw [hset, Finset.card_union_of_disjoint hdisj, hcard]

lemma card_sq (n : â„•) : ((Pfin n).powerset.filter isSq).card = 5 * n + 1 := by
  induction n with
  | zero => exact count_zero
  | succ k ih => rw [count_succ, ih]; ring

theorem putnam_2019_b1
    (n : â„•)
    (Pn : Set (Fin 2 â†’ â„¤))
    (pZtoR : (Fin 2 â†’ â„¤) â†’ EuclideanSpace â„ (Fin 2))
    (sPnsquare : Finset (Fin 2 â†’ â„¤) â†’ Prop)
    (hPn : Pn = {p | (p 0 = 0 âˆ§ p 1 = 0) âˆ¨ (âˆƒ k â‰¤ n, (p 0) ^ 2 + (p 1) ^ 2 = 2 ^ k)})
    (hpZtoR : âˆ€ p i, (pZtoR p) i = p i)
    (sPnsquare_def : âˆ€ sPn : Finset (Fin 2 â†’ â„¤), sPnsquare sPn â†” (sPn.card = 4 âˆ§ âˆƒ p4 : Fin 4 â†’ (Fin 2 â†’ â„¤), Set.range p4 = sPn âˆ§ (âˆƒ s > 0, âˆ€ i : Fin 4, dist (pZtoR (p4 i) : EuclideanSpace â„ (Fin 2)) (pZtoR (p4 (i + 1))) = s) âˆ§ (dist (pZtoR (p4 0)) (pZtoR (p4 2)) = dist (pZtoR (p4 1)) (pZtoR (p4 3)))))
    : {sPn : Finset (Fin 2 â†’ â„¤) | (sPn : Set (Fin 2 â†’ â„¤)) âŠ† Pn âˆ§ sPnsquare sPn}.encard = putnam_2019_b1_solution n := by
  have key : âˆ€ S : Finset (Fin 2 â†’ â„¤),
      ((S : Set (Fin 2 â†’ â„¤)) âŠ† Pn âˆ§ sPnsquare S) â†” S âˆˆ (Pfin n).powerset.filter isSq := by
    intro S
    have hsub : (S : Set (Fin 2 â†’ â„¤)) âŠ† Pn â†” S âŠ† Pfin n := by
      rw [hPn]
      constructor
      Â· intro h p hp
        exact (mem_Pfin n p).2 (h (Finset.mem_coe.2 hp))
      Â· intro h p hp
        exact (mem_Pfin n p).1 (h (Finset.mem_coe.1 hp))
    rw [sPnsquare_def, Finset.mem_filter, Finset.mem_powerset, â† int_iff_isSq S, hsub]
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    apply exists_congr
    intro p4
    apply and_congr Iff.rfl
    exact real_iff_int pZtoR hpZtoR p4
  have hset : {sPn : Finset (Fin 2 â†’ â„¤) | (sPn : Set (Fin 2 â†’ â„¤)) âŠ† Pn âˆ§ sPnsquare sPn}
      = (((Pfin n).powerset.filter isSq : Finset (Finset (Fin 2 â†’ â„¤))) : Set (Finset (Fin 2 â†’ â„¤))) := by
    ext S
    simp only [Set.mem_setOf_eq, Finset.mem_coe]
    exact key S
  rw [hset, Set.encard_coe_eq_coe_finsetCard, card_sq] <;>
    first | rfl | simp [putnam_2019_b1_solution]

#print axioms putnam_2019_b1
