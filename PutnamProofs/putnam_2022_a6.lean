import Mathlib

open Set

-- Note: uses (ℕ → ℝ) instead of (Fin (2 * n) → ℝ)
-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2022_a6_solution : ℕ → ℕ := (fun n : ℕ => n)
/--
Let $n$ be a positive integer. Determine, in terms of $n$, the largest integer $m$ with the following property: There exist real numbers $x_1,\dots,x_{2n}$ with $-1< x_1< x_2<\cdots< x_{2n}<1$ such that the sum of the lengths of the $n$ intervals $[x_1^{2k-1},x_2^{2k-1}],[x_3^{2k-1},x_4^{2k-1}],\dots,[x_{2n-1}^{2k-1},x_{2n}^{2k-1}]$ is equal to $1$ for all integers $k$ with $1 \leq k \leq m$.
-/
lemma putnam_2022_a6_construction (n : ℕ) (hn : 0 < n) :
    ∃ x : ℕ → ℝ, StrictMono x ∧ -1 < x 1 ∧ x (2 * n) < 1 ∧
      ∀ k ∈ Icc 1 n, ∑ i ∈ Icc 1 n,
        ((x (2 * i) : ℝ) ^ (2 * k - 1) - (x (2 * i - 1)) ^ (2 * k - 1)) = 1 := by
  set N : ℝ := 2 * (n:ℝ) + 1 with hN
  have hNpos : 0 < N := by positivity
  let x : ℕ → ℝ := fun j => if j ≤ 2 * n then Real.cos ((N - j) * Real.pi / N) else j
  have hx : ∀ j, j ≤ 2 * n → x j = Real.cos ((N - j) * Real.pi / N) := fun j hj => if_pos hj
  have hx' : ∀ j, ¬ j ≤ 2 * n → x j = j := fun j hj => if_neg hj
  have hmono : StrictMono x := by
    intro a b hab
    by_cases hb : b ≤ 2 * n
    · rw [hx a (by omega), hx b hb]
      have hb' : (b:ℝ) ≤ 2 * n := by exact_mod_cast hb
      have hab' : (a:ℝ) < b := by exact_mod_cast hab
      have ha0 : (0:ℝ) ≤ a := Nat.cast_nonneg a
      have hpi := Real.pi_pos
      apply Real.cos_lt_cos_of_nonneg_of_le_pi
      · have : 0 ≤ N - b := by rw [hN]; linarith
        positivity
      · rw [div_le_iff₀ hNpos]; nlinarith
      · apply div_lt_div_of_pos_right _ hNpos
        nlinarith
    · rw [hx' b hb]
      by_cases ha : a ≤ 2 * n
      · rw [hx a ha]
        have : (2:ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
        linarith [Real.cos_le_one ((N - a) * Real.pi / N)]
      · rw [hx' a ha]; exact_mod_cast hab
  have hx0 : x 0 = -1 := by
    rw [hx 0 (by omega), Nat.cast_zero, sub_zero, mul_div_assoc, mul_div_cancel₀ _ hNpos.ne', Real.cos_pi]
  refine ⟨x, hmono, ?_, ?_, ?_⟩
  · rw [← hx0]; exact hmono (by norm_num)
  · rw [hx _ le_rfl, ← Real.cos_zero]
    have hpi := Real.pi_pos
    have e : (N - ((2*n : ℕ) : ℝ)) = 1 := by push_cast; rw [hN]; ring
    rw [e, one_mul]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
    · rw [div_le_iff₀ hNpos]
      have : (1:ℝ) ≤ N := by rw [hN]; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
      nlinarith
    · positivity
  · intro k hk
    rw [mem_Icc] at hk
    obtain ⟨m, hm⟩ : ∃ m, m = 2 * k - 1 := ⟨_, rfl⟩
    rw [← hm]
    have hmodd : Odd m := ⟨k - 1, by omega⟩
    have key : ∀ (f : ℕ → ℝ) (p : ℕ), ∑ i ∈ Finset.Icc 1 p, (f (2 * i) - f (2 * i - 1))
        = ∑ j ∈ Finset.range (2 * p + 1), (-1 : ℝ) ^ j * f j - f 0 := by
      intro f p
      induction p with
      | zero => simp
      | succ p ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih, show 2 * (p + 1) + 1 = 2 * p + 1 + 1 + 1 by ring,
          Finset.sum_range_succ _ (2 * p + 1 + 1), Finset.sum_range_succ _ (2 * p + 1),
          show 2 * (p + 1) - 1 = 2 * p + 1 by omega, show 2 * (p + 1) = 2 * p + 1 + 1 by ring]
        have h1 : (-1 : ℝ) ^ (2 * p + 1) = -1 := Odd.neg_one_pow ⟨p, rfl⟩
        have h2 : (-1 : ℝ) ^ (2 * p + 1 + 1) = 1 := Even.neg_one_pow ⟨p + 1, by ring⟩
        rw [h1, h2]; ring
    have hk2 : ∑ i ∈ Finset.Icc 1 n, (x (2 * i) ^ m - x (2 * i - 1) ^ m)
        = ∑ j ∈ Finset.range (2 * n + 1), (-1 : ℝ) ^ j * x j ^ m - x 0 ^ m :=
      key (fun j => x j ^ m) n
    simp only [Set.toFinset_Icc]
    rw [hk2]
    simp only [hx0, hmodd.neg_one_pow]
    set θ : ℝ := 2 * ((n:ℝ) + 1) * Real.pi / N with hθ
    have hterm : ∀ j ∈ Finset.range (2 * n + 1), (-1 : ℝ) ^ j * x j ^ m = - Real.cos (j * θ) ^ m := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [hx j (by omega)]
      have e1 : (N - j) * Real.pi / N = Real.pi - j * Real.pi / N := by
        field_simp
      have e2 : (j:ℝ) * θ = j * Real.pi / N + j * Real.pi := by
        have : 2 * ((n:ℝ) + 1) = N + 1 := by rw [hN]; ring
        rw [hθ, this]; field_simp; ring
      rw [e1, Real.cos_pi_sub, e2, Real.cos_add_nat_mul_pi, hmodd.neg_pow, mul_pow, ← pow_mul,
        mul_comm j m, pow_mul, hmodd.neg_one_pow]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
    suffices h : ∑ j ∈ Finset.range (2 * n + 1), Real.cos (j * θ) ^ m = 0 by
      rw [h]; ring
    apply Complex.ofReal_injective
    push_cast
    set z : ℂ := Complex.exp (θ * Complex.I) with hz
    have hc : ∀ j : ℕ, Complex.cos (j * θ) = (z ^ j + (z⁻¹) ^ j) / 2 := by
      intro j
      rw [Complex.cos, hz, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      ring_nf
    simp only [hc, div_pow, add_pow]
    rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_eq_zero, zero_div]
    intro t ht
    rw [Finset.mem_range] at ht
    rw [← Finset.sum_mul]
    have hw : ∑ j ∈ Finset.range (2 * n + 1), (z ^ j) ^ t * ((z⁻¹) ^ j) ^ (m - t) = 0 := by
      have : ∀ j : ℕ, (z ^ j) ^ t * ((z⁻¹) ^ j) ^ (m - t) = (z ^ t * (z⁻¹) ^ (m - t)) ^ j := by
        intro j
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm j t, mul_comm j (m - t)]
      simp only [this]
      have hw' : z ^ t * (z⁻¹) ^ (m - t) = Complex.exp (((2 * t - m : ℤ) : ℂ) * (θ * Complex.I)) := by
        rw [hz, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
          Nat.cast_sub (by omega)]
        congr 1
        push_cast; ring
      rw [hw']
      have hNc : (2 * (n:ℂ) + 1) ≠ 0 := by exact_mod_cast (show 2 * n + 1 ≠ 0 by omega)
      have hθc : (θ : ℂ) = 2 * ((n:ℂ) + 1) * Real.pi / (2 * (n:ℂ) + 1) := by
        rw [hθ, hN]; push_cast; ring
      have hcancel : 2 * ((n:ℂ) + 1) * Real.pi / (2 * (n:ℂ) + 1) * (2 * (n:ℂ) + 1)
          = 2 * ((n:ℂ) + 1) * Real.pi := div_mul_cancel₀ _ hNc
      have key2 : ∀ c : ℂ, (2 * (n:ℂ) + 1) * (c * (θ * Complex.I))
          = c * ((n:ℂ) + 1) * (2 * Real.pi * Complex.I) := by
        intro c
        rw [hθc]
        linear_combination (c * Complex.I) * hcancel
      have hne : Complex.exp (((2 * t - m : ℤ) : ℂ) * (θ * Complex.I)) ≠ 1 := by
        intro h
        rw [Complex.exp_eq_one_iff] at h
        obtain ⟨q, hq⟩ := h
        have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero]
        have : (((2 * t - m : ℤ) : ℂ) * ((n:ℂ) + 1)) * (2 * Real.pi * Complex.I)
            = ((q : ℂ) * (2 * (n:ℂ) + 1)) * (2 * Real.pi * Complex.I) := by
          rw [← key2, hq]; ring
        have h2 := mul_right_cancel₀ hpiI this
        have h3 : (2 * t - m : ℤ) * ((n:ℤ) + 1) = q * (2 * (n:ℤ) + 1) := by
          exact_mod_cast h2
        have h4 : (2 * t - m : ℤ) = (2 * (n:ℤ) + 1) * (2 * q - (2 * t - m)) := by
          linear_combination 2 * h3
        generalize hc' : 2 * q - (2 * t - m : ℤ) = c at h4
        have b1 : (2 * t - m : ℤ) < 2 * (n:ℤ) + 1 := by omega
        have b2 : -(2 * (n:ℤ) + 1) < (2 * t - m : ℤ) := by omega
        rw [h4] at b1 b2
        have c1 : c < 1 := by nlinarith
        have c2 : -1 < c := by nlinarith
        have : c = 0 := by omega
        rw [this, mul_zero] at h4
        obtain ⟨r, hr⟩ := hmodd
        omega
      rw [geom_sum_eq hne, ← Complex.exp_nat_mul]
      have : ((2 * n + 1 : ℕ) : ℂ) * (((2 * t - m : ℤ) : ℂ) * (θ * Complex.I))
          = (((2 * t - m : ℤ) * (n + 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have e0 : ((2 * n + 1 : ℕ) : ℂ) = 2 * (n:ℂ) + 1 := by push_cast; ring
        rw [e0, key2]
        push_cast
        try ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]
    rw [hw, zero_mul]

lemma putnam_2022_a6_no_n_succ (n : ℕ) (hn : 0 < n) (x : ℕ → ℝ)
    (hx : StrictMono x) (h1 : -1 < x 1) (h2 : x (2 * n) < 1) :
    ¬ ∀ k ∈ Icc 1 (n + 1), ∑ i ∈ Icc 1 n,
        ((x (2 * i) : ℝ) ^ (2 * k - 1) - (x (2 * i - 1)) ^ (2 * k - 1)) = 1 := by
  have key : ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (y : σ → ℝ),
      (∀ j, Odd j → j ≤ Fintype.card σ → ∑ i, y i ^ j = 0) →
      ∏ i, (1 + y i) = ∏ i, (1 - y i) := by
    intro σ _ _ y h
    have hE : ∀ m, MvPolynomial.aeval y (MvPolynomial.esymm σ ℝ m)
        = ∑ t ∈ Finset.univ.powersetCard m, ∏ i ∈ t, y i := by
      intro m
      simp [MvPolynomial.esymm, map_sum, map_prod]
    have hP : ∀ m, MvPolynomial.aeval y (MvPolynomial.psum σ ℝ m) = ∑ i, y i ^ m := by
      intro m
      simp [MvPolynomial.psum]
    have he : ∀ k, Odd k → k ≤ Fintype.card σ →
        (∑ t ∈ Finset.univ.powersetCard k, ∏ i ∈ t, y i) = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk hkc
        have hN := congrArg (MvPolynomial.aeval y) (MvPolynomial.mul_esymm_eq_sum σ ℝ k)
        simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, hE, hP] at hN
        have hz : ∀ (s : Finset (ℕ × ℕ)), (∀ a ∈ s, a.1 + a.2 = k ∧ a.1 < k) →
            ∑ a ∈ s, (-1 : ℝ) ^ a.1 * (∑ t ∈ Finset.univ.powersetCard a.1, ∏ i ∈ t, y i)
              * ∑ i, y i ^ a.2 = 0 := by
          intro s hs
          apply Finset.sum_eq_zero
          intro a ha
          obtain ⟨ha1, ha2⟩ := hs a ha
          rcases Nat.even_or_odd a.1 with h1 | h1
          · have : Odd a.2 := by
              rw [Nat.odd_iff] at hk ⊢
              rw [Nat.even_iff] at h1
              omega
            rw [h a.2 this (by omega), mul_zero]
          · rw [ih a.1 ha2 h1 (by omega), mul_zero, zero_mul]
        rw [hz _ (fun a ha => by
          simp only [Finset.mem_filter] at ha
          exact ⟨by simpa using ha.1, ha.2⟩), mul_zero] at hN
        have : (k:ℝ) ≠ 0 := by
          have := hk.pos
          positivity
        exact (mul_eq_zero.mp hN).resolve_left this
    have p1 : ∏ i, (1 + y i) = ∑ j ∈ Finset.range (Fintype.card σ + 1),
        ∑ t ∈ Finset.univ.powersetCard j, ∏ i ∈ t, y i := by
      rw [Finset.prod_one_add, Finset.sum_powerset, Finset.card_univ]
    have p2 : ∏ i, (1 - y i) = ∑ j ∈ Finset.range (Fintype.card σ + 1),
        (-1 : ℝ) ^ j * ∑ t ∈ Finset.univ.powersetCard j, ∏ i ∈ t, y i := by
      simp only [sub_eq_add_neg]
      rw [Finset.prod_one_add, Finset.sum_powerset, Finset.card_univ]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [Finset.prod_neg, (Finset.mem_powersetCard.mp ht).2]
    rw [p1, p2]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rcases Nat.even_or_odd j with hj' | hj'
    · rw [hj'.neg_one_pow, one_mul]
    · rw [he j hj' (by simp only [Finset.mem_range] at hj; omega), mul_zero]
  intro H
  obtain ⟨y, hy0, hy1, hy2⟩ : ∃ y : Option (Fin n ⊕ Fin n) → ℝ, y none = -1 ∧
      (∀ i : Fin n, y (some (Sum.inl i)) = x (2 * (i.val + 1))) ∧
      (∀ i : Fin n, y (some (Sum.inr i)) = - x (2 * (i.val + 1) - 1)) :=
    ⟨fun o => o.elim (-1) (Sum.elim (fun i : Fin n => x (2 * (i.val + 1)))
      (fun i : Fin n => - x (2 * (i.val + 1) - 1))), rfl, fun _ => rfl, fun _ => rfl⟩
  have hI : ∀ (f : ℕ → ℝ) (m : ℕ), ∑ i ∈ Icc 1 m, f i = ∑ i ∈ Finset.range m, f (i + 1) := by
    intro f m
    simp only [Set.toFinset_Icc]
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
  have hy : ∀ j, Odd j → j ≤ Fintype.card (Option (Fin n ⊕ Fin n)) →
      ∑ i, y i ^ j = 0 := by
    intro j hj hjc
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin] at hjc
    have hj2 := Nat.odd_iff.mp hj
    have hk' : 1 ≤ (j + 1) / 2 ∧ (j + 1) / 2 ≤ n + 1 := by omega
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
  have h0 : ∏ i, (1 + y i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ none) (by rw [hy0]; ring)
  rw [h0] at hk
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hk.symm
  rcases i with _ | (i | i)
  · rw [hy0] at hi
    norm_num at hi
  · rw [hy1] at hi
    have := i.isLt
    have : x (2 * (i.val + 1)) ≤ x (2 * n) := hx.monotone (by omega)
    linarith
  · rw [hy2] at hi
    have : x 1 ≤ x (2 * (i.val + 1) - 1) := hx.monotone (by omega)
    linarith

lemma Icc_succ_subset (n m : ℕ) (h : n < m) :
    Icc 1 (n + 1) ⊆ Icc 1 m := by
  exact Set.Icc_subset_Icc le_rfl (Nat.succ_le_of_lt h)

theorem putnam_2022_a6
    (n : ℕ) (hn : 0 < n) :
    IsGreatest
      {m : ℕ | ∃ x : ℕ → ℝ,
        StrictMono x ∧ -1 < x 1 ∧ x (2 * n) < 1 ∧
        ∀ k ∈ Icc 1 m, ∑ i ∈ Icc 1 n, ((x (2 * i) : ℝ) ^ (2 * k - 1) - (x (2 * i - 1)) ^ (2 * k - 1)) = 1}
    (putnam_2022_a6_solution n) := by
  constructor
  · exact putnam_2022_a6_construction n hn
  · intro m hm
    obtain ⟨x, hx, h1, h2, hk⟩ := hm
    show m ≤ n
    by_contra hlt
    push_neg at hlt
    apply putnam_2022_a6_no_n_succ n hn x hx h1 h2
    intro k hk'
    exact hk k (Icc_succ_subset n m hlt hk')

#print axioms putnam_2022_a6
