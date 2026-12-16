import Mathlib

open Filter Topology

-- The answer below is PutnamBench's reference answer, given to the prover.
noncomputable abbrev putnam_2021_b2_solution : ℝ := 2 / 3
/--
Determine the maximum value of the sum $S = \sum_{n=1}^\infty \frac{n}{2^n}(a_1a_2 \dots a_n)^{1/n}$ over all sequences $a_1,a_2,a_3,\dots$ of nonnegative real numbers satisfying $\sum_{k=1}^\infty a_k=1$.
-/
-- Pointwise AM-GM bound (weights `4^k`, using `∏_{k≤n} 4^k = 2^{n(n+1)}`).
lemma b2_amgm (a : ℕ+ → ℝ) (h0 : ∀ k, 0 ≤ a k) (n : ℕ+) :
    (n / 2 ^ (n : ℕ) * (∏ k ∈ Finset.Icc 1 n, a k) ^ (1 / n : ℝ) : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 n, (4 : ℝ) ^ (k : ℕ) * a k / 2 ^ (2 * (n : ℕ) + 1) := by
  have hn0 : (n : ℕ) ≠ 0 := n.pos.ne'
  have hnpos : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hcard : (Finset.Icc 1 n).card = (n : ℕ) := by
    rw [PNat.card_Icc]; simp
  have hsum0 : ∀ m : ℕ, (∑ i ∈ Finset.Icc 1 m, i) * 2 = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]; ring
  have hsum : ∑ k ∈ Finset.Icc 1 n, (k : ℕ) = ∑ i ∈ Finset.Icc 1 (n : ℕ), i := by
    refine Finset.sum_bij (fun k _ => (k : ℕ)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      exact ⟨k.pos, hk.2⟩
    · intro k _ l _ h
      exact PNat.coe_injective h
    · intro b hb
      obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
      have hb0 : 0 < b := by omega
      exact ⟨⟨b, hb0⟩, Finset.mem_Icc.mpr ⟨PNat.one_le _, (PNat.coe_le_coe _ _).mp hb2⟩, rfl⟩
    · intro k _; rfl
  have h2 : 2 * ∑ i ∈ Finset.Icc 1 (n : ℕ), i = ((n : ℕ) + 1) * (n : ℕ) := by
    rw [mul_comm 2, hsum0]; ring
  have hprod : ∏ k ∈ Finset.Icc 1 n, (4 : ℝ) ^ (k : ℕ) = (2 ^ ((n : ℕ) + 1)) ^ (n : ℕ) := by
    rw [Finset.prod_pow_eq_pow_sum, hsum, show (4 : ℝ) = 2 ^ 2 by norm_num,
      ← pow_mul (2 : ℝ) 2, h2, pow_mul]
  have hP : 0 ≤ ∏ k ∈ Finset.Icc 1 n, a k := Finset.prod_nonneg fun k _ => h0 k
  have hz : ∀ k ∈ Finset.Icc 1 n, 0 ≤ (4 : ℝ) ^ (k : ℕ) * a k :=
    fun k _ => mul_nonneg (by positivity) (h0 k)
  have hpr : ∀ (s : Finset ℕ+) (f : ℕ+ → ℝ) (r : ℝ), (∀ i ∈ s, 0 ≤ f i) →
      ∏ i ∈ s, f i ^ r = (∏ i ∈ s, f i) ^ r := by
    intro s f r
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert x s hx ih =>
      intro h
      rw [Finset.prod_insert hx, Finset.prod_insert hx,
        ih (fun i hi => h i (Finset.mem_insert_of_mem hi)),
        Real.mul_rpow (h x (Finset.mem_insert_self _ _))
          (Finset.prod_nonneg fun i hi => h i (Finset.mem_insert_of_mem hi))]
  have am : ∏ k ∈ Finset.Icc 1 n, ((4 : ℝ) ^ (k : ℕ) * a k) ^ (1 / ((n : ℕ) : ℝ))
      ≤ ∑ k ∈ Finset.Icc 1 n, 1 / ((n : ℕ) : ℝ) * ((4 : ℝ) ^ (k : ℕ) * a k) :=
    Real.geom_mean_le_arith_mean_weighted (Finset.Icc 1 n)
      (fun _ => 1 / ((n : ℕ) : ℝ)) (fun k => (4 : ℝ) ^ (k : ℕ) * a k)
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, hcard, nsmul_eq_mul]; field_simp) hz
  rw [hpr _ _ _ hz, Finset.prod_mul_distrib, hprod,
    Real.mul_rpow (by positivity) hP, one_div ((n : ℕ) : ℝ),
    Real.pow_rpow_inv_natCast (by positivity) hn0, ← Finset.mul_sum] at am
  show ((n : ℕ) : ℝ) / 2 ^ (n : ℕ) * (∏ k ∈ Finset.Icc 1 n, a k) ^ (1 / ((n : ℕ) : ℝ)) ≤ _
  rw [one_div ((n : ℕ) : ℝ), ← Finset.sum_div]
  generalize (∏ k ∈ Finset.Icc 1 n, a k) ^ (((n : ℕ) : ℝ))⁻¹ = P at am ⊢
  generalize ∑ k ∈ Finset.Icc 1 n, (4 : ℝ) ^ (k : ℕ) * a k = S at am ⊢
  have key : ((n : ℕ) : ℝ) * (2 ^ ((n : ℕ) + 1) * P) ≤ S := by
    have := mul_le_mul_of_nonneg_left am hnpos.le
    rwa [mul_inv_cancel_left₀ hnpos.ne'] at this
  have e : ((n : ℕ) : ℝ) / 2 ^ (n : ℕ) * P
      = ((n : ℕ) : ℝ) * (2 ^ ((n : ℕ) + 1) * P) / 2 ^ (2 * (n : ℕ) + 1) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity),
      show 2 * (n : ℕ) + 1 = (n : ℕ) + ((n : ℕ) + 1) by ring,
      pow_add (2 : ℝ) (n : ℕ) ((n : ℕ) + 1)]
    ring
  rw [e]
  exact div_le_div_of_nonneg_right key (by positivity)
lemma b2_bound_hasSum (a : ℕ+ → ℝ) (h0 : ∀ k, 0 ≤ a k) (hs : Summable a)
    (h1 : ∑' k, a k = 1) :
    HasSum (fun n : ℕ+ =>
      ∑ k ∈ Finset.Icc 1 n, (4 : ℝ) ^ (k : ℕ) * a k / 2 ^ (2 * (n : ℕ) + 1)) (2 / 3) := by
  let g : ℕ+ × ℕ+ → ℝ := fun p =>
    if p.1 ≤ p.2 then (4 : ℝ) ^ (p.1 : ℕ) * a p.1 / 2 ^ (2 * (p.2 : ℕ) + 1) else 0
  have hg0 : ∀ p, 0 ≤ g p := by
    intro p
    simp only [g]
    split_ifs
    · have := h0 p.1
      positivity
    · exact le_rfl
  have hin : ∀ k : ℕ+, HasSum (fun n => g (k, n)) (2 / 3 * a k) := by
    intro k
    let i : ℕ → ℕ+ := fun m => ⟨(k : ℕ) + m, Nat.add_pos_left k.pos m⟩
    have hi : Function.Injective i := by
      intro x y h
      have := congrArg (fun z : ℕ+ => (z : ℕ)) h
      simpa [i] using this
    refine (hi.hasSum_iff ?_).mp ?_
    · intro n hn
      simp only [g]
      rw [if_neg]
      intro hkn
      apply hn
      have : (k : ℕ) ≤ (n : ℕ) := hkn
      refine ⟨(n : ℕ) - k, ?_⟩
      apply PNat.eq
      show (k : ℕ) + ((n : ℕ) - k) = n
      omega
    · have e : (fun n => g (k, n)) ∘ i = fun m : ℕ => a k / 2 * (1 / 4 : ℝ) ^ m := by
        funext m
        have hle : k ≤ i m := by
          show (k : ℕ) ≤ (k : ℕ) + m
          omega
        simp only [Function.comp, g, if_pos hle]
        have hc : ((i m : ℕ+) : ℕ) = (k : ℕ) + m := rfl
        have h2 : (2:ℝ)^(2*((k:ℕ)+m)+1) = 4^(k:ℕ) * 4^m * 2 := by
          rw [pow_succ, pow_mul, ← pow_add]
          norm_num
        rw [hc, h2, div_pow, one_pow, mul_assoc, mul_div_mul_left _ _ (by positivity)]
        ring
      rw [e]
      have := (hasSum_geometric_of_lt_one (r := (1/4 : ℝ)) (by norm_num) (by norm_num)).mul_left (a k / 2)
      have hv : 2 / 3 * a k = a k / 2 * (1 - 1/4 : ℝ)⁻¹ := by
        rw [show (1 - 1/4 : ℝ)⁻¹ = 4/3 by norm_num]
        ring
      rw [hv]
      exact this
  have hsg : Summable g := by
    rw [summable_prod_of_nonneg hg0]
    exact ⟨fun k => (hin k).summable,
      (hs.mul_left (2/3)).congr fun k => ((hin k).tsum_eq).symm⟩
  have hG : HasSum g (2 / 3) := by
    have := hsg.hasSum.prod_fiberwise hin
    have e : ∑' p, g p = 2 / 3 := by
      rw [← this.tsum_eq, tsum_mul_left, h1, mul_one]
    rw [← e]; exact hsg.hasSum
  have hG' : HasSum (g ∘ (Equiv.prodComm ℕ+ ℕ+)) (2 / 3) :=
    (Equiv.prodComm ℕ+ ℕ+).hasSum_iff.mpr hG
  refine hG'.prod_fiberwise (fun n => ?_)
  show HasSum (fun k => g (k, n)) _
  have : ∑ k ∈ Finset.Icc 1 n, (4 : ℝ) ^ (k : ℕ) * a k / 2 ^ (2 * (n : ℕ) + 1)
      = ∑ k ∈ Finset.Icc 1 n, g (k, n) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [g, if_pos (Finset.mem_Icc.mp hk).2]
  rw [this]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  have : ¬ k ≤ n := fun h => hk (Finset.mem_Icc.mpr ⟨PNat.one_le k, h⟩)
  simp [g, this]
lemma b2_ex_hasSum_one : HasSum (fun k : ℕ+ => (3 / 4 ^ (k : ℕ) : ℝ)) 1 := by
  rw [← Equiv.pnatEquivNat.symm.hasSum_iff]
  have h : ((fun k : ℕ+ => (3 / 4 ^ (k : ℕ) : ℝ)) ∘ Equiv.pnatEquivNat.symm)
      = fun n : ℕ => 3/4 * (1/4 : ℝ)^n := by
    funext n
    have hc : ((Equiv.pnatEquivNat.symm n : ℕ+) : ℕ) = n + 1 := rfl
    show (3 : ℝ) / 4 ^ ((Equiv.pnatEquivNat.symm n : ℕ+) : ℕ) = _
    rw [hc, pow_succ, div_pow, one_pow]
    ring
  rw [h]
  have := (hasSum_geometric_of_lt_one (r := (1/4 : ℝ)) (by norm_num) (by norm_num)).mul_left (3/4)
  have e1 : (3/4 : ℝ) * (1 - 1/4)⁻¹ = 1 := by norm_num
  rwa [e1] at this
lemma b2_ex_prod (n : ℕ+) :
    (∏ k ∈ Finset.Icc 1 n, (3 / 4 ^ (k : ℕ) : ℝ)) ^ (1 / n : ℝ) = 3 / 2 ^ ((n : ℕ) + 1) := by
  have key : ∀ m : ℕ, ∏ k ∈ Finset.Icc 1 m, (3 / 4 ^ k : ℝ) = (3 / 2 ^ (m + 1)) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
      rw [div_pow, div_pow, div_mul_div_comm, ← pow_succ,
        show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      have e : (m + 1) * m + 2 * (m + 1) = (m + 1 + 1) * (m + 1) := by ring
      rw [e]
  have h : ∏ k ∈ Finset.Icc 1 n, (3 / 4 ^ (k : ℕ) : ℝ)
      = ∏ k ∈ Finset.Icc 1 (n : ℕ), (3 / 4 ^ k : ℝ) := by
    refine Finset.prod_nbij (fun k : ℕ+ => (k : ℕ)) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢
      exact ⟨k.pos, by exact_mod_cast hk.2⟩
    · intro x _ y _ hxy
      exact PNat.coe_injective hxy
    · intro m hm
      simp only [Finset.coe_Icc, Set.mem_Icc, Set.mem_image] at hm ⊢
      have hpos : 0 < m := by omega
      exact ⟨⟨m, hpos⟩, ⟨PNat.one_le _, (PNat.coe_le_coe _ _).1 hm.2⟩, rfl⟩
    · intro k _
      rfl
  rw [h, key, one_div]
  exact Real.pow_rpow_inv_natCast (by positivity) n.ne_zero
lemma b2_ex_series :
    HasSum (fun n : ℕ+ => (n / 2 ^ (n : ℕ) * (3 / 2 ^ ((n : ℕ) + 1)) : ℝ)) (2 / 3) := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1/4 : ℝ)) (by norm_num)).mul_left (3/2)
  have e : (3/2 : ℝ) * ((1/4) / (1 - 1/4)^2) = 2/3 := by norm_num
  rw [e] at h
  have h2 : HasSum ((fun n : ℕ => (3/2 : ℝ) * (n * (1/4)^n)) ∘ ((↑) : ℕ+ → ℕ)) (2/3) := by
    rw [PNat.coe_injective.hasSum_iff]
    · exact h
    · intro x hx
      have : x = 0 := by
        by_contra hne
        exact hx ⟨⟨x, Nat.pos_of_ne_zero hne⟩, rfl⟩
      subst this
      simp
  refine h2.congr_fun (fun n => ?_)
  simp only [Function.comp]
  have h4 : (4:ℝ)^(n:ℕ) = 2^(n:ℕ) * 2^(n:ℕ) := by
    rw [← mul_pow]; norm_num
  rw [pow_succ, div_pow, one_pow, h4]
  field_simp
  try ring

theorem putnam_2021_b2 :
    IsGreatest
      {S | ∃ a : ℕ+ → ℝ, (∑' k, a k = 1) ∧ (∀ k, 0 ≤ a k) ∧
        S = ∑' n : ℕ+, n / 2 ^ (n : ℕ) * (∏ k ∈ Finset.Icc 1 n, a k) ^ (1 / n : ℝ)}
      putnam_2021_b2_solution := by
  rw [show putnam_2021_b2_solution = (2 / 3 : ℝ) from rfl]
  constructor
  · refine ⟨fun k => (3 / 4 ^ (k : ℕ) : ℝ), b2_ex_hasSum_one.tsum_eq, ?_, ?_⟩
    · intro k; positivity
    · have h : HasSum (fun n : ℕ+ =>
          (n / 2 ^ (n : ℕ) * (∏ k ∈ Finset.Icc 1 n, (3 / 4 ^ (k : ℕ) : ℝ)) ^ (1 / n : ℝ) : ℝ))
          (2 / 3) := by
        convert b2_ex_series using 1
        funext n
        rw [b2_ex_prod]
      exact h.tsum_eq.symm
  · rintro S ⟨a, h1, h0, rfl⟩
    have hs : Summable a := by
      by_contra hns
      rw [tsum_eq_zero_of_not_summable hns] at h1
      norm_num at h1
    have hb := b2_bound_hasSum a h0 hs h1
    have hnn : ∀ n : ℕ+, (0 : ℝ) ≤
        n / 2 ^ (n : ℕ) * (∏ k ∈ Finset.Icc 1 n, a k) ^ (1 / n : ℝ) := by
      intro n
      apply mul_nonneg (by positivity)
      exact Real.rpow_nonneg (Finset.prod_nonneg fun k _ => h0 k) _
    have hsum : Summable (fun n : ℕ+ =>
        (n / 2 ^ (n : ℕ) * (∏ k ∈ Finset.Icc 1 n, a k) ^ (1 / n : ℝ) : ℝ)) :=
      Summable.of_nonneg_of_le hnn (b2_amgm a h0) hb.summable
    exact hasSum_le (b2_amgm a h0) hsum.hasSum hb

#print axioms putnam_2021_b2
