import Mathlib

open Set Nat

-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2007_a4_solution : Set (Polynomial ℝ) := {f : Polynomial ℝ | ∃ d : ℕ, ∃ c ≥ (1 : ℤ) - d, ∀ n : ℝ, f.eval n = (1 / 9) * ((10 ^ c) * (9 * n + 1) ^ d - 1)}
/--
A \emph{repunit} is a positive integer whose digits in base 10 are all ones. Find all polynomials $f$ with real coefficients such that if $n$ is a repunit, then so is $f(n)$.
-/
lemma repunit_iff (x : ℝ) :
    (x > 0 ∧ x = (Nat.floor x : ℝ) ∧ ∀ d ∈ Nat.digits 10 (Nat.floor x), d = 1) ↔
      ∃ k : ℕ, 1 ≤ k ∧ x = ((10 : ℝ) ^ k - 1) / 9 := by
  have key : ∀ L : List ℕ, (∀ d ∈ L, d = 1) → Nat.ofDigits 10 L * 9 + 1 = 10 ^ L.length := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a L ih =>
      intro h
      have ha : a = 1 := h a (by simp)
      have := ih (fun d hd => h d (by simp [hd]))
      rw [Nat.ofDigits_cons, List.length_cons, pow_succ, ha]
      omega
  constructor
  · rintro ⟨hx, hfl, hd⟩
    have hm := key _ hd
    rw [Nat.ofDigits_digits] at hm
    refine ⟨(Nat.digits 10 (Nat.floor x)).length, ?_, ?_⟩
    · by_contra hlt
      have h0 : (Nat.digits 10 (Nat.floor x)).length = 0 := by omega
      rw [h0, pow_zero] at hm
      have : Nat.floor x = 0 := by omega
      rw [this, Nat.cast_zero] at hfl
      linarith
    · have : ((Nat.floor x : ℕ) : ℝ) * 9 + 1 = 10 ^ (Nat.digits 10 (Nat.floor x)).length := by
        exact_mod_cast hm
      rw [← hfl] at this
      linarith
  · rintro ⟨k, hk, rfl⟩
    have hr := key (List.replicate k 1) (fun d hd => (List.mem_replicate.mp hd).2)
    rw [List.length_replicate] at hr
    obtain ⟨r, hrdef⟩ : ∃ r, r = Nat.ofDigits 10 (List.replicate k 1) := ⟨_, rfl⟩
    rw [← hrdef] at hr
    have hcast : ((10:ℝ)^k - 1)/9 = (r:ℝ) := by
      have : (r:ℝ)*9+1 = 10^k := by exact_mod_cast hr
      linarith
    have hdig : Nat.digits 10 r = List.replicate k 1 := by
      rw [hrdef]
      apply Nat.digits_ofDigits 10 (by norm_num)
      · intro l hl
        rw [(List.mem_replicate.mp hl).2]
        norm_num
      · intro h
        rw [(List.mem_replicate.mp (List.getLast_mem h)).2]
        norm_num
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [h] at hr
        have := Nat.pow_le_pow_right (by norm_num : 0 < 10) hk
        rw [pow_one] at this
        omega
      · exact h
    rw [hcast, Nat.floor_natCast]
    refine ⟨?_, rfl, ?_⟩
    · exact_mod_cast hr0
    · rw [hdig]
      intro d hd
      exact (List.mem_replicate.mp hd).2

lemma sol_forward (f : Polynomial ℝ) (hf : f ∈ putnam_2007_a4_solution)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ j : ℕ, 1 ≤ j ∧ f.eval (((10 : ℝ) ^ k - 1) / 9) = ((10 : ℝ) ^ j - 1) / 9 := by
  obtain ⟨d, c, hc, h⟩ := hf
  have hkd : (0:ℤ) ≤ ((k:ℤ) - 1) * (d:ℤ) := by
    apply mul_nonneg
    · have : (1:ℤ) ≤ k := by exact_mod_cast hk
      linarith
    · exact_mod_cast Nat.zero_le d
  have hj : (1:ℤ) ≤ c + ((k*d : ℕ) : ℤ) := by
    push_cast
    nlinarith
  obtain ⟨j, hjeq⟩ : ∃ j : ℕ, (j:ℤ) = c + ((k*d : ℕ) : ℤ) :=
    ⟨(c + ((k*d : ℕ) : ℤ)).toNat, Int.toNat_of_nonneg (by linarith)⟩
  refine ⟨j, by omega, ?_⟩
  have e : (10:ℝ)^j = 10^c * ((10:ℝ)^k)^d := by
    calc (10:ℝ)^j = (10:ℝ)^((j:ℤ)) := (zpow_natCast _ _).symm
      _ = 10^c * ((10:ℝ)^k)^d := by
        rw [hjeq, zpow_add₀ (by norm_num), zpow_natCast, pow_mul]
  rw [h]
  have h9 : 9 * (((10:ℝ) ^ k - 1) / 9) + 1 = 10 ^ k := by ring
  rw [h9, e]
  ring

lemma backward_reduce (f : Polynomial ℝ)
    (hf : ∀ k : ℕ, 1 ≤ k → ∃ j : ℕ, 1 ≤ j ∧
      f.eval (((10 : ℝ) ^ k - 1) / 9) = ((10 : ℝ) ^ j - 1) / 9) :
    ∃ g : Polynomial ℝ,
      (∀ k : ℕ, 1 ≤ k → ∃ j : ℕ, 1 ≤ j ∧ g.eval ((10 : ℝ) ^ k) = (10 : ℝ) ^ j) ∧
      ∀ n : ℝ, f.eval n = (g.eval (9 * n + 1) - 1) / 9 := by
  refine ⟨Polynomial.C 9 * f.comp (Polynomial.C (1/9) * (Polynomial.X - Polynomial.C 1)) + Polynomial.C 1, ?_, ?_⟩
  · intro k hk
    obtain ⟨j, hj, h⟩ := hf k hk
    refine ⟨j, hj, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X]
    have : (1/9 : ℝ) * (10^k - 1) = (10^k-1)/9 := by ring
    rw [this, h]; ring
  · intro n
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X]
    have : (1/9:ℝ) * (9*n+1-1) = n := by ring
    rw [this]; ring

lemma poly_powers (g : Polynomial ℝ)
    (hg : ∀ k : ℕ, 1 ≤ k → ∃ j : ℕ, 1 ≤ j ∧ g.eval ((10 : ℝ) ^ k) = (10 : ℝ) ^ j) :
    ∃ d : ℕ, ∃ c : ℤ, (1 : ℤ) - d ≤ c ∧ ∀ y : ℝ, g.eval y = (10 : ℝ) ^ c * y ^ d := by
  have key : ∀ p q : ℤ, p < q → 10 * (10:ℝ)^p ≤ (10:ℝ)^q := by
    intro p q hpq
    have := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 10) (show p + 1 ≤ q by omega)
    rw [zpow_add_one₀ (by norm_num)] at this
    linarith
  have hg0 : g ≠ 0 := by
    intro h
    obtain ⟨j, -, hj⟩ := hg 1 le_rfl
    rw [h] at hj
    simp only [Polynomial.eval_zero] at hj
    have := pow_pos (by norm_num : (0:ℝ) < 10) j
    linarith
  have ha0 : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
  have rep : ∀ k : ℕ, 1 ≤ k → ∃ j : ℕ, 1 ≤ j ∧
      g.eval ((10:ℝ)^k) / ((10:ℝ)^k)^g.natDegree
        = (10:ℝ)^((j:ℤ) - ((k*g.natDegree : ℕ):ℤ)) := by
    intro k hk
    obtain ⟨j, hj1, hj⟩ := hg k hk
    refine ⟨j, hj1, ?_⟩
    rw [hj, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, pow_mul]
  have hlim : Filter.Tendsto
      (fun k : ℕ => g.eval ((10:ℝ)^k) / ((10:ℝ)^k)^g.natDegree) Filter.atTop
      (nhds g.leadingCoeff) := by
    have h1 : Filter.Tendsto (fun x : ℝ =>
        ((g.eval x) - g.leadingCoeff * x ^ g.natDegree) / (g.leadingCoeff * x ^ g.natDegree))
        Filter.atTop (nhds 0) :=
      (Polynomial.isEquivalent_atTop_lead g).isLittleO.tendsto_div_nhds_zero
    have h3 : Filter.Tendsto (fun x : ℝ =>
        g.leadingCoeff * (((g.eval x) - g.leadingCoeff * x ^ g.natDegree) /
          (g.leadingCoeff * x ^ g.natDegree)) + g.leadingCoeff)
        Filter.atTop (nhds (g.leadingCoeff * 0 + g.leadingCoeff)) :=
      (h1.const_mul g.leadingCoeff).add_const g.leadingCoeff
    rw [mul_zero, zero_add] at h3
    have h2 : Filter.Tendsto (fun x : ℝ => g.eval x / x ^ g.natDegree) Filter.atTop
        (nhds g.leadingCoeff) := by
      refine h3.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with x hx
      have hx' : x ^ g.natDegree ≠ 0 := by positivity
      field_simp
      try ring
    exact h2.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hu_pos : ∀ k : ℕ, 1 ≤ k →
      0 < g.eval ((10:ℝ)^k) / ((10:ℝ)^k)^g.natDegree := by
    intro k hk
    obtain ⟨j, -, hj⟩ := rep k hk
    rw [hj]; positivity
  generalize g.leadingCoeff = a at hlim ha0
  have ha_pos : 0 < a := by
    have : 0 ≤ a := ge_of_tendsto hlim
      (Filter.eventually_atTop.2 ⟨1, fun k hk => (hu_pos k hk).le⟩)
    exact lt_of_le_of_ne this (Ne.symm ha0)
  have disc : ∀ m m' : ℤ, |(10:ℝ)^m - a| < a/10 → |(10:ℝ)^m' - a| < a/10 → m = m' := by
    intro m m' h1 h2
    rw [abs_lt] at h1 h2
    rcases lt_trichotomy m m' with h | h | h
    · have := key m m' h
      linarith [h1.1, h2.2]
    · exact h
    · have := key m' m h
      linarith [h1.2, h2.1]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (a/10) (div_pos ha_pos (by norm_num))
  have step : ∀ k, N+1 ≤ k →
      g.eval ((10:ℝ)^k) / ((10:ℝ)^k)^g.natDegree
        = g.eval ((10:ℝ)^(k+1)) / ((10:ℝ)^(k+1))^g.natDegree := by
    intro k hk
    obtain ⟨j, -, hj⟩ := rep k (by omega)
    obtain ⟨j', -, hj'⟩ := rep (k+1) (by omega)
    have h1 : dist (g.eval ((10:ℝ)^k) / ((10:ℝ)^k)^g.natDegree) a < a/10 :=
      hN k (by omega)
    have h2 : dist (g.eval ((10:ℝ)^(k+1)) / ((10:ℝ)^(k+1))^g.natDegree) a < a/10 :=
      hN (k+1) (by omega)
    rw [hj, Real.dist_eq] at h1
    rw [hj', Real.dist_eq] at h2
    rw [hj, hj', disc _ _ h1 h2]
  have const : ∀ n : ℕ,
      g.eval ((10:ℝ)^(N+1+n)) / ((10:ℝ)^(N+1+n))^g.natDegree
        = g.eval ((10:ℝ)^(N+1)) / ((10:ℝ)^(N+1))^g.natDegree := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => exact (step (N+1+n) (by omega)).symm.trans ih
  obtain ⟨j0, -, hj0⟩ := rep (N+1) (by omega)
  obtain ⟨c, hc⟩ : ∃ c : ℤ, g.eval ((10:ℝ)^(N+1)) / ((10:ℝ)^(N+1))^g.natDegree
      = (10:ℝ)^c := ⟨_, hj0⟩
  have hv : ∀ n : ℕ, g.eval ((10:ℝ)^(N+1+n))
      = (10:ℝ)^c * ((10:ℝ)^(N+1+n))^g.natDegree := by
    intro n
    have h := const n
    rw [hc] at h
    rw [div_eq_iff (by positivity)] at h
    exact h
  have hpoly : g = Polynomial.C ((10:ℝ)^c) * Polynomial.X ^ g.natDegree := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (10:ℝ)^(N+1+n)) ?_ ?_
    · intro x y hxy
      have hxy' : (10:ℝ)^(N+1+x) = 10^(N+1+y) := hxy
      have h : (10:ℕ)^(N+1+x) = 10^(N+1+y) := by exact_mod_cast hxy'
      have := Nat.pow_right_injective (by norm_num : 2 ≤ 10) h
      omega
    · intro n
      simp only [Set.mem_setOf_eq, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact hv n
  have hall : ∀ y : ℝ, g.eval y = (10:ℝ)^c * y^g.natDegree := by
    intro y
    have := congrArg (Polynomial.eval y) hpoly
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X] at this
    exact this
  refine ⟨g.natDegree, c, ?_, hall⟩
  by_contra hlt
  push_neg at hlt
  obtain ⟨j, hj1, hj⟩ := hg 1 le_rfl
  have e1 : (10:ℝ)^(j:ℤ) = (10:ℝ)^(c + (g.natDegree:ℤ)) := by
    rw [zpow_natCast, ← hj, hall, zpow_add₀ (by norm_num), zpow_natCast]
    simp
  have h3 := key (c + g.natDegree) j (by omega)
  have hp : (0:ℝ) < (10:ℝ)^(c + (g.natDegree:ℤ)) := by positivity
  rw [← e1] at hp
  rw [e1] at h3
  linarith

theorem putnam_2007_a4
    (S : Set (Polynomial ℝ))
    (repunit : ℝ → Prop)
    (hrepunit : ∀ x, repunit x ↔ x > 0 ∧ x = floor x ∧ ∀ d ∈ (digits 10 (floor x)), d = 1)
    (hS : ∀ f, f ∈ S ↔ (∀ n : ℝ, repunit n → repunit (f.eval n)))
    : (S = putnam_2007_a4_solution) := by
  ext f
  rw [hS]
  constructor
  · intro h
    have hf : ∀ k : ℕ, 1 ≤ k → ∃ j : ℕ, 1 ≤ j ∧
        f.eval (((10 : ℝ) ^ k - 1) / 9) = ((10 : ℝ) ^ j - 1) / 9 := by
      intro k hk
      have hr : repunit (((10 : ℝ) ^ k - 1) / 9) :=
        (hrepunit _).2 ((repunit_iff _).2 ⟨k, hk, rfl⟩)
      have h2 := (hrepunit _).1 (h _ hr)
      obtain ⟨j, hj, hj'⟩ := (repunit_iff _).1 h2
      exact ⟨j, hj, hj'⟩
    obtain ⟨g, hg, hfg⟩ := backward_reduce f hf
    obtain ⟨d, c, hc, hgc⟩ := poly_powers g hg
    refine ⟨d, c, hc, fun n => ?_⟩
    rw [hfg n, hgc]
    ring
  · intro h n hn
    obtain ⟨k, hk, rfl⟩ := (repunit_iff n).1 ((hrepunit n).1 hn)
    obtain ⟨j, hj, hj'⟩ := sol_forward f h k hk
    rw [hrepunit, repunit_iff]
    exact ⟨j, hj, hj'⟩

#print axioms putnam_2007_a4
