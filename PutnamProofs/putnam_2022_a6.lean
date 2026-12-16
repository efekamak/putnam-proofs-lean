import Mathlib

open Set

-- Note: uses (â„• â†’ â„) instead of (Fin (2 * n) â†’ â„)
-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2022_a6_solution : â„• â†’ â„• := (fun n : â„• => n)
/--
Let $n$ be a positive integer. Determine, in terms of $n$, the largest integer $m$ with the following property: There exist real numbers $x_1,\dots,x_{2n}$ with $-1< x_1< x_2<\cdots< x_{2n}<1$ such that the sum of the lengths of the $n$ intervals $[x_1^{2k-1},x_2^{2k-1}],[x_3^{2k-1},x_4^{2k-1}],\dots,[x_{2n-1}^{2k-1},x_{2n}^{2k-1}]$ is equal to $1$ for all integers $k$ with $1 \leq k \leq m$.
-/
lemma putnam_2022_a6_construction (n : â„•) (hn : 0 < n) :
    âˆƒ x : â„• â†’ â„, StrictMono x âˆ§ -1 < x 1 âˆ§ x (2 * n) < 1 âˆ§
      âˆ€ k âˆˆ Icc 1 n, âˆ‘ i âˆˆ Icc 1 n,
        ((x (2 * i) : â„) ^ (2 * k - 1) - (x (2 * i - 1)) ^ (2 * k - 1)) = 1 := by
  set N : â„ := 2 * (n:â„) + 1 with hN
  have hNpos : 0 < N := by positivity
  let x : â„• â†’ â„ := fun j => if j â‰¤ 2 * n then Real.cos ((N - j) * Real.pi / N) else j
  have hx : âˆ€ j, j â‰¤ 2 * n â†’ x j = Real.cos ((N - j) * Real.pi / N) := fun j hj => if_pos hj
  have hx' : âˆ€ j, Â¬ j â‰¤ 2 * n â†’ x j = j := fun j hj => if_neg hj
  have hmono : StrictMono x := by
    intro a b hab
    by_cases hb : b â‰¤ 2 * n
    Â· rw [hx a (by omega), hx b hb]
      have hb' : (b:â„) â‰¤ 2 * n := by exact_mod_cast hb
      have hab' : (a:â„) < b := by exact_mod_cast hab
      have ha0 : (0:â„) â‰¤ a := Nat.cast_nonneg a
      have hpi := Real.pi_pos
      apply Real.cos_lt_cos_of_nonneg_of_le_pi
      Â· have : 0 â‰¤ N - b := by rw [hN]; linarith
        positivity
      Â· rw [div_le_iffâ‚€ hNpos]; nlinarith
      Â· apply div_lt_div_of_pos_right _ hNpos
        nlinarith
    Â· rw [hx' b hb]
      by_cases ha : a â‰¤ 2 * n
      Â· rw [hx a ha]
        have : (2:â„) â‰¤ b := by exact_mod_cast (show 2 â‰¤ b by omega)
        linarith [Real.cos_le_one ((N - a) * Real.pi / N)]
      Â· rw [hx' a ha]; exact_mod_cast hab
  have hx0 : x 0 = -1 := by
    rw [hx 0 (by omega), Nat.cast_zero, sub_zero, mul_div_assoc, mul_div_cancelâ‚€ _ hNpos.ne', Real.cos_pi]
  refine âŸ¨x, hmono, ?_, ?_, ?_âŸ©
  Â· rw [â† hx0]; exact hmono (by norm_num)
  Â· rw [hx _ le_rfl, â† Real.cos_zero]
    have hpi := Real.pi_pos
    have e : (N - ((2*n : â„•) : â„)) = 1 := by push_cast; rw [hN]; ring
    rw [e, one_mul]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
    Â· rw [div_le_iffâ‚€ hNpos]
      have : (1:â„) â‰¤ N := by rw [hN]; have : (0:â„) â‰¤ n := Nat.cast_nonneg n; linarith
      nlinarith
    Â· positivity
  Â· intro k hk
    rw [mem_Icc] at hk
    obtain âŸ¨m, hmâŸ© : âˆƒ m, m = 2 * k - 1 := âŸ¨_, rflâŸ©
    rw [â† hm]
    have hmodd : Odd m := âŸ¨k - 1, by omegaâŸ©
    have key : âˆ€ (f : â„• â†’ â„) (p : â„•), âˆ‘ i âˆˆ Finset.Icc 1 p, (f (2 * i) - f (2 * i - 1))
        = âˆ‘ j âˆˆ Finset.range (2 * p + 1), (-1 : â„) ^ j * f j - f 0 := by
      intro f p
      induction p with
      | zero => simp
      | succ p ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih, show 2 * (p + 1) + 1 = 2 * p + 1 + 1 + 1 by ring,
          Finset.sum_range_succ _ (2 * p + 1 + 1), Finset.sum_range_succ _ (2 * p + 1),
          show 2 * (p + 1) - 1 = 2 * p + 1 by omega, show 2 * (p + 1) = 2 * p + 1 + 1 by ring]
        have h1 : (-1 : â„) ^ (2 * p + 1) = -1 := Odd.neg_one_pow âŸ¨p, rflâŸ©
        have h2 : (-1 : â„) ^ (2 * p + 1 + 1) = 1 := Even.neg_one_pow âŸ¨p + 1, by ringâŸ©
        rw [h1, h2]; ring
    have hk2 : âˆ‘ i âˆˆ Finset.Icc 1 n, (x (2 * i) ^ m - x (2 * i - 1) ^ m)
        = âˆ‘ j âˆˆ Finset.range (2 * n + 1), (-1 : â„) ^ j * x j ^ m - x 0 ^ m :=
      key (fun j => x j ^ m) n
    simp only [Set.toFinset_Icc]
    rw [hk2]
    simp only [hx0, hmodd.neg_one_pow]
    set Î¸ : â„ := 2 * ((n:â„) + 1) * Real.pi / N with hÎ¸
    have hterm : âˆ€ j âˆˆ Finset.range (2 * n + 1), (-1 : â„) ^ j * x j ^ m = - Real.cos (j * Î¸) ^ m := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [hx j (by omega)]
      have e1 : (N - j) * Real.pi / N = Real.pi - j * Real.pi / N := by
        field_simp
      have e2 : (j:â„) * Î¸ = j * Real.pi / N + j * Real.pi := by
        have : 2 * ((n:â„) + 1) = N + 1 := by rw [hN]; ring
        rw [hÎ¸, this]; field_simp; ring
      rw [e1, Real.cos_pi_sub, e2, Real.cos_add_nat_mul_pi, hmodd.neg_pow, mul_pow, â† pow_mul,
        mul_comm j m, pow_mul, hmodd.neg_one_pow]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
    suffices h : âˆ‘ j âˆˆ Finset.range (2 * n + 1), Real.cos (j * Î¸) ^ m = 0 by
      rw [h]; ring
    apply Complex.ofReal_injective
    push_cast
    set z : â„‚ := Complex.exp (Î¸ * Complex.I) with hz
    have hc : âˆ€ j : â„•, Complex.cos (j * Î¸) = (z ^ j + (zâ»Â¹) ^ j) / 2 := by
      intro j
      rw [Complex.cos, hz, â† Complex.exp_neg, â† Complex.exp_nat_mul, â† Complex.exp_nat_mul]
      ring_nf
    simp only [hc, div_pow, add_pow]
    rw [â† Finset.sum_div, Finset.sum_comm, Finset.sum_eq_zero, zero_div]
    intro t ht
    rw [Finset.mem_range] at ht
    rw [â† Finset.sum_mul]
    have hw : âˆ‘ j âˆˆ Finset.range (2 * n + 1), (z ^ j) ^ t * ((zâ»Â¹) ^ j) ^ (m - t) = 0 := by
      have : âˆ€ j : â„•, (z ^ j) ^ t * ((zâ»Â¹) ^ j) ^ (m - t) = (z ^ t * (zâ»Â¹) ^ (m - t)) ^ j := by
        intro j
        rw [mul_pow, â† pow_mul, â† pow_mul, â† pow_mul, â† pow_mul, mul_comm j t, mul_comm j (m - t)]
      simp only [this]
      have hw' : z ^ t * (zâ»Â¹) ^ (m - t) = Complex.exp (((2 * t - m : â„¤) : â„‚) * (Î¸ * Complex.I)) := by
        rw [hz, â† Complex.exp_neg, â† Complex.exp_nat_mul, â† Complex.exp_nat_mul, â† Complex.exp_add,
          Nat.cast_sub (by omega)]
        congr 1
        push_cast; ring
      rw [hw']
      have hNc : (2 * (n:â„‚) + 1) â‰  0 := by exact_mod_cast (show 2 * n + 1 â‰  0 by omega)
      have hÎ¸c : (Î¸ : â„‚) = 2 * ((n:â„‚) + 1) * Real.pi / (2 * (n:â„‚) + 1) := by
        rw [hÎ¸, hN]; push_cast; ring
      have hcancel : 2 * ((n:â„‚) + 1) * Real.pi / (2 * (n:â„‚) + 1) * (2 * (n:â„‚) + 1)
          = 2 * ((n:â„‚) + 1) * Real.pi := div_mul_cancelâ‚€ _ hNc
      have key2 : âˆ€ c : â„‚, (2 * (n:â„‚) + 1) * (c * (Î¸ * Complex.I))
          = c * ((n:â„‚) + 1) * (2 * Real.pi * Complex.I) := by
        intro c
        rw [hÎ¸c]
        linear_combination (c * Complex.I) * hcancel
      have hne : Complex.exp (((2 * t - m : â„¤) : â„‚) * (Î¸ * Complex.I)) â‰  1 := by
        intro h
        rw [Complex.exp_eq_one_iff] at h
        obtain âŸ¨q, hqâŸ© := h
        have hpiI : (2 * Real.pi * Complex.I : â„‚) â‰  0 := by
          simp [Real.pi_ne_zero]
        have : (((2 * t - m : â„¤) : â„‚) * ((n:â„‚) + 1)) * (2 * Real.pi * Complex.I)
            = ((q : â„‚) * (2 * (n:â„‚) + 1)) * (2 * Real.pi * Complex.I) := by
          rw [â† key2, hq]; ring
        have h2 := mul_right_cancelâ‚€ hpiI this
        have h3 : (2 * t - m : â„¤) * ((n:â„¤) + 1) = q * (2 * (n:â„¤) + 1) := by
          exact_mod_cast h2
        have h4 : (2 * t - m : â„¤) = (2 * (n:â„¤) + 1) * (2 * q - (2 * t - m)) := by
          linear_combination 2 * h3
        generalize hc' : 2 * q - (2 * t - m : â„¤) = c at h4
        have b1 : (2 * t - m : â„¤) < 2 * (n:â„¤) + 1 := by omega
        have b2 : -(2 * (n:â„¤) + 1) < (2 * t - m : â„¤) := by omega
        rw [h4] at b1 b2
        have c1 : c < 1 := by nlinarith
        have c2 : -1 < c := by nlinarith
        have : c = 0 := by omega
        rw [this, mul_zero] at h4
        obtain âŸ¨r, hrâŸ© := hmodd
        omega
      rw [geom_sum_eq hne, â† Complex.exp_nat_mul]
      have : ((2 * n + 1 : â„•) : â„‚) * (((2 * t - m : â„¤) : â„‚) * (Î¸ * Complex.I))
          = (((2 * t - m : â„¤) * (n + 1) : â„¤) : â„‚) * (2 * Real.pi * Complex.I) := by
        have e0 : ((2 * n + 1 : â„•) : â„‚) = 2 * (n:â„‚) + 1 := by push_cast; ring
        rw [e0, key2]
        push_cast
        try ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]
    rw [hw, zero_mul]

lemma putnam_2022_a6_no_n_succ (n : â„•) (hn : 0 < n) (x : â„• â†’ â„)
    (hx : StrictMono x) (h1 : -1 < x 1) (h2 : x (2 * n) < 1) :
    Â¬ âˆ€ k âˆˆ Icc 1 (n + 1), âˆ‘ i âˆˆ Icc 1 n,
        ((x (2 * i) : â„) ^ (2 * k - 1) - (x (2 * i - 1)) ^ (2 * k - 1)) = 1 := by
  have key : âˆ€ (Ïƒ : Type) [Fintype Ïƒ] [DecidableEq Ïƒ] (y : Ïƒ â†’ â„),
      (âˆ€ j, Odd j â†’ j â‰¤ Fintype.card Ïƒ â†’ âˆ‘ i, y i ^ j = 0) â†’
      âˆ i, (1 + y i) = âˆ i, (1 - y i) := by
    intro Ïƒ _ _ y h
    have hE : âˆ€ m, MvPolynomial.aeval y (MvPolynomial.esymm Ïƒ â„ m)
        = âˆ‘ t âˆˆ Finset.univ.powersetCard m, âˆ i âˆˆ t, y i := by
      intro m
      simp [MvPolynomial.esymm, map_sum, map_prod]
    have hP : âˆ€ m, MvPolynomial.aeval y (MvPolynomial.psum Ïƒ â„ m) = âˆ‘ i, y i ^ m := by
      intro m
      simp [MvPolynomial.psum]
    have he : âˆ€ k, Odd k â†’ k â‰¤ Fintype.card Ïƒ â†’
        (âˆ‘ t âˆˆ Finset.univ.powersetCard k, âˆ i âˆˆ t, y i) = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk hkc
        have hN := congrArg (MvPolynomial.aeval y) (MvPolynomial.mul_esymm_eq_sum Ïƒ â„ k)
        simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, hE, hP] at hN
        have hz : âˆ€ (s : Finset (â„• Ã— â„•)), (âˆ€ a âˆˆ s, a.1 + a.2 = k âˆ§ a.1 < k) â†’
            âˆ‘ a âˆˆ s, (-1 : â„) ^ a.1 * (âˆ‘ t âˆˆ Finset.univ.powersetCard a.1, âˆ i âˆˆ t, y i)
              * âˆ‘ i, y i ^ a.2 = 0 := by
          intro s hs
          apply Finset.sum_eq_zero
          intro a ha
          obtain âŸ¨ha1, ha2âŸ© := hs a ha
          rcases Nat.even_or_odd a.1 with h1 | h1
          Â· have : Odd a.2 := by
              rw [Nat.odd_iff] at hk âŠ¢
              rw [Nat.even_iff] at h1
              omega
            rw [h a.2 this (by omega), mul_zero]
          Â· rw [ih a.1 ha2 h1 (by omega), mul_zero, zero_mul]
        rw [hz _ (fun a ha => by
          simp only [Finset.mem_filter] at ha
          exact âŸ¨by simpa using ha.1, ha.2âŸ©), mul_zero] at hN
        have : (k:â„) â‰  0 := by
          have := hk.pos
          positivity
        exact (mul_eq_zero.mp hN).resolve_left this
    have p1 : âˆ i, (1 + y i) = âˆ‘ j âˆˆ Finset.range (Fintype.card Ïƒ + 1),
        âˆ‘ t âˆˆ Finset.univ.powersetCard j, âˆ i âˆˆ t, y i := by
      rw [Finset.prod_one_add, Finset.sum_powerset, Finset.card_univ]
    have p2 : âˆ i, (1 - y i) = âˆ‘ j âˆˆ Finset.range (Fintype.card Ïƒ + 1),
        (-1 : â„) ^ j * âˆ‘ t âˆˆ Finset.univ.powersetCard j, âˆ i âˆˆ t, y i := by
      simp only [sub_eq_add_neg]
      rw [Finset.prod_one_add, Finset.sum_powerset, Finset.card_univ]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [Finset.prod_neg, (Finset.mem_powersetCard.mp ht).2]
    rw [p1, p2]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rcases Nat.even_or_odd j with hj' | hj'
    Â· rw [hj'.neg_one_pow, one_mul]
    Â· rw [he j hj' (by simp only [Finset.mem_range] at hj; omega), mul_zero]
  intro H
  obtain âŸ¨y, hy0, hy1, hy2âŸ© : âˆƒ y : Option (Fin n âŠ• Fin n) â†’ â„, y none = -1 âˆ§
      (âˆ€ i : Fin n, y (some (Sum.inl i)) = x (2 * (i.val + 1))) âˆ§
      (âˆ€ i : Fin n, y (some (Sum.inr i)) = - x (2 * (i.val + 1) - 1)) :=
    âŸ¨fun o => o.elim (-1) (Sum.elim (fun i : Fin n => x (2 * (i.val + 1)))
      (fun i : Fin n => - x (2 * (i.val + 1) - 1))), rfl, fun _ => rfl, fun _ => rflâŸ©
  have hI : âˆ€ (f : â„• â†’ â„) (m : â„•), âˆ‘ i âˆˆ Icc 1 m, f i = âˆ‘ i âˆˆ Finset.range m, f (i + 1) := by
    intro f m
    simp only [Set.toFinset_Icc]
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
  have hy : âˆ€ j, Odd j â†’ j â‰¤ Fintype.card (Option (Fin n âŠ• Fin n)) â†’
      âˆ‘ i, y i ^ j = 0 := by
    intro j hj hjc
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin] at hjc
    have hj2 := Nat.odd_iff.mp hj
    have hk' : 1 â‰¤ (j + 1) / 2 âˆ§ (j + 1) / 2 â‰¤ n + 1 := by omega
    have hkj : 2 * ((j + 1) / 2) - 1 = j := by omega
    have := H ((j + 1) / 2) (by
      simp only [Set.mem_Icc, Finset.mem_Icc]
      exact hk')
    rw [hkj, hI, Finset.sum_sub_distrib] at this
    simp only [Fintype.sum_option, Fintype.sum_sum_type, hy0, hy1, hy2, hj.neg_pow,
      one_pow, Finset.sum_neg_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun i => x (2 * (i + 1)) ^ j),
      Fin.sum_univ_eq_sum_range (fun i => x (2 * (i + 1) - 1) ^ j)]
    linarith
  have hk := key _ y hy
  have h0 : âˆ i, (1 + y i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ none) (by rw [hy0]; ring)
  rw [h0] at hk
  obtain âŸ¨i, -, hiâŸ© := Finset.prod_eq_zero_iff.mp hk.symm
  rcases i with _ | (i | i)
  Â· rw [hy0] at hi
    norm_num at hi
  Â· rw [hy1] at hi
    have := i.isLt
    have : x (2 * (i.val + 1)) â‰¤ x (2 * n) := hx.monotone (by omega)
    linarith
  Â· rw [hy2] at hi
    have : x 1 â‰¤ x (2 * (i.val + 1) - 1) := hx.monotone (by omega)
    linarith

lemma Icc_succ_subset (n m : â„•) (h : n < m) :
    Icc 1 (n + 1) âŠ† Icc 1 m := by
  exact Set.Icc_subset_Icc le_rfl (Nat.succ_le_of_lt h)

theorem putnam_2022_a6
    (n : â„•) (hn : 0 < n) :
    IsGreatest
      {m : â„• | âˆƒ x : â„• â†’ â„,
        StrictMono x âˆ§ -1 < x 1 âˆ§ x (2 * n) < 1 âˆ§
        âˆ€ k âˆˆ Icc 1 m, âˆ‘ i âˆˆ Icc 1 n, ((x (2 * i) : â„) ^ (2 * k - 1) - (x (2 * i - 1)) ^ (2 * k - 1)) = 1}
    (putnam_2022_a6_solution n) := by
  constructor
  Â· exact putnam_2022_a6_construction n hn
  Â· intro m hm
    obtain âŸ¨x, hx, h1, h2, hkâŸ© := hm
    show m â‰¤ n
    by_contra hlt
    push_neg at hlt
    apply putnam_2022_a6_no_n_succ n hn x hx h1 h2
    intro k hk'
    exact hk k (Icc_succ_subset n m hlt hk')

#print axioms putnam_2022_a6
