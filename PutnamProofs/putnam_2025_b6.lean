import Mathlib

open Real

-- The answer below is PutnamBench's reference answer, given to the prover.
noncomputable abbrev putnam_2025_b6_solution : ℝ := 1 / 4

/--
Let $\mathbb{N} = \{1, 2, 3, \ldots\}$. Find the largest real constant $r$ such that
there exists a function $g: \mathbb{N} \to \mathbb{N}$ such that
$$g(n+1) - g(n) \geq (g(g(n)))^r$$
for all $n \in \mathbb{N}$.
-/
lemma witness (n : ℕ) (hn : 0 < n) :
    (((fun m : ℕ => m ^ 2) ((fun m : ℕ => m ^ 2) n) : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤
      (((fun m : ℕ => m ^ 2) (n + 1) : ℕ) : ℝ) - (((fun m : ℕ => m ^ 2) n : ℕ) : ℝ) := by
  simp only []
  push_cast
  have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : (((n : ℝ) ^ 2) ^ 2) = (n : ℝ) ^ (4 : ℕ) := by ring
  have h2 : ((n : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = (n : ℝ) := by
    have := Real.pow_rpow_inv_natCast h0 (show (4 : ℕ) ≠ 0 by norm_num)
    simpa [one_div] using this
  rw [h1, h2]
  nlinarith
lemma g_strictMono (r : ℝ) (g : ℕ → ℕ) (hpos : ∀ n : ℕ, 0 < n → 0 < g n)
    (h : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ))
    (m n : ℕ) (hm : 0 < m) (hmn : m < n) : g m < g n := by
  have step : ∀ k, 0 < k → g k < g (k+1) := by
    intro k hk
    have h1 := h k hk
    have h2 : 0 < g (g k) := hpos _ (hpos k hk)
    have h3 : (0:ℝ) < (g (g k) : ℝ) := by exact_mod_cast h2
    have h4 : 0 < (g (g k) : ℝ) ^ r := Real.rpow_pos_of_pos h3 r
    have : (g k : ℝ) < (g (k+1) : ℝ) := by linarith
    exact_mod_cast this
  have key : ∀ j, m + 1 ≤ j → g m < g j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact step m hm
    | succ k hk ih => exact lt_trans ih (step k (by omega))
  exact key n hmn
lemma g_eventually_ge (r : ℝ) (hr : 0 < r) (g : ℕ → ℕ) (hpos : ∀ n : ℕ, 0 < n → 0 < g n)
    (h : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ)) :
    ∃ N : ℕ, 0 < N ∧ ∀ n, N ≤ n → n + 2 ≤ g n := by
  have mono := g_strictMono r g hpos h
  have step : ∀ n, 0 < n → g n + 1 ≤ g (n+1) := fun n hn => mono n (n+1) hn (by omega)
  have gap : ∀ m n, 0 < m → m ≤ n → g m + (n - m) ≤ g n := by
    intro m n hm hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have := step k (by omega)
      omega
  have ge : ∀ n, 0 < n → n ≤ g n := by
    intro n hn
    have h1 := gap 1 n one_pos hn
    have h2 := hpos 1 one_pos
    omega
  by_contra hc
  push_neg at hc
  have ub : ∀ m, 0 < m → g m ≤ m + 1 := by
    intro m hm
    obtain ⟨n, h1, h2⟩ := hc m hm
    have := gap m n hm h1
    omega
  obtain ⟨k, hk⟩ := exists_nat_gt ((2:ℝ) ^ (1/r))
  have hn : 0 < k + 1 := Nat.succ_pos k
  have gg : k + 1 ≤ g (g (k+1)) := le_trans (ge _ hn) (ge _ (hpos _ hn))
  have h0 : (0:ℝ) ≤ (2:ℝ) ^ (1/r) := by positivity
  have hk' : (2:ℝ) ^ (1/r) < ((k+1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have e : ((2:ℝ) ^ (1/r)) ^ r = 2 := by
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hr.ne', Real.rpow_one]
  have h3 : (2:ℝ) < ((k+1 : ℕ) : ℝ) ^ r := by
    have := Real.rpow_lt_rpow h0 hk' hr
    rwa [e] at this
  have h4 : ((k+1 : ℕ) : ℝ) ^ r ≤ (g (g (k+1)) : ℝ) ^ r :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast gg) hr.le
  have h5 := h (k+1) hn
  have h6 : g (k+1+1) ≤ g (k+1) + 2 := by
    have := ub (k+1+1) (by omega)
    have := ge (k+1) hn
    omega
  have h7 : (g (k+1+1) : ℝ) ≤ (g (k+1) : ℝ) + 2 := by exact_mod_cast h6
  linarith
lemma g_growth_upper (r : ℝ) (hr : 0 < r) (g : ℕ → ℕ) (hpos : ∀ n : ℕ, 0 < n → 0 < g n)
    (h : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ))
    (n : ℕ) (hn : 0 < n) (hg : n + 2 ≤ g n) :
    (g (n + 2) : ℝ) ^ r ≤ (g (n + 1) : ℝ) := by
  have hmono : g (n + 2) ≤ g (g n) := by
    rcases eq_or_lt_of_le hg with heq | hlt
    · exact le_of_eq (congrArg g heq)
    · exact (g_strictMono r g hpos h (n + 2) (g n) (by omega) hlt).le
  have hcast : (g (n + 2) : ℝ) ≤ (g (g n) : ℝ) := by exact_mod_cast hmono
  have h1 : (g (n + 2) : ℝ) ^ r ≤ (g (g n) : ℝ) ^ r :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hcast hr.le
  have h2 := h n hn
  have h3 : (0 : ℝ) ≤ (g n : ℝ) := Nat.cast_nonneg _
  linarith
lemma g_growth_lower (r : ℝ) (hr : 1 / 4 < r) (g : ℕ → ℕ) (hpos : ∀ n : ℕ, 0 < n → 0 < g n)
    (h : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ))
    (α : ℝ) : ∃ N : ℕ, ∀ n, N ≤ n → (n : ℝ) ^ α ≤ (g n : ℝ) := by
  have hr0 : 0 < r := by linarith
  obtain ⟨N0, hN0pos, hN0⟩ := g_eventually_ge r hr0 g hpos h
  let P : ℝ → Prop := fun a => ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c * (n:ℝ) ^ a ≤ (g n : ℝ)
  have step : ∀ a : ℝ, 0 ≤ a → P a → P (r * a^2 + 1) := by
    rintro a ha ⟨c, hc, N, hN⟩
    obtain ⟨b, hb⟩ : ∃ b, b = r * a^2 := ⟨_, rfl⟩
    suffices P (b + 1) by rwa [← hb]
    have hb0 : 0 ≤ b := by rw [hb]; positivity
    have hca : 0 < c ^ a := Real.rpow_pos_of_pos hc a
    obtain ⟨K, hK⟩ : ∃ K, K = (c * c ^ a) ^ r := ⟨_, rfl⟩
    have hK0 : 0 < K := by rw [hK]; positivity
    obtain ⟨M, hM⟩ : ∃ M, M = N + N0 + 1 := ⟨_, rfl⟩
    have key : ∀ n : ℕ, M ≤ n → K * (n:ℝ)^b ≤ (g (n+1) : ℝ) - g n := by
      intro n hn
      have hn1 : 0 < n := by omega
      have hnr : (0:ℝ) < n := by exact_mod_cast hn1
      have h1 := hN0 n (by omega)
      have h2 := hN (g n) (by omega)
      have h3 := hN n (by omega)
      have h4 : (c * (n:ℝ)^a)^a ≤ ((g n : ℕ) : ℝ)^a :=
        Real.rpow_le_rpow (by positivity) h3 ha
      have h5 : c * c^a * (n:ℝ)^(a*a) ≤ (g (g n) : ℝ) := by
        rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul hnr.le] at h4
        calc c * c^a * (n:ℝ)^(a*a) = c * (c^a * (n:ℝ)^(a*a)) := by ring
          _ ≤ c * ((g n : ℕ) : ℝ)^a := mul_le_mul_of_nonneg_left h4 hc.le
          _ ≤ _ := h2
      have h6 := Real.rpow_le_rpow (by positivity) h5 hr0.le
      have h7 : (c * c^a * (n:ℝ)^(a*a))^r = K * (n:ℝ)^b := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hnr.le,
          show a*a*r = b by rw [hb]; ring, hK]
      rw [h7] at h6
      exact h6.trans (h n hn1)
    have sum : ∀ m : ℕ, M ≤ m → ∀ j : ℕ, (j:ℝ) * (K * (m:ℝ)^b) ≤ (g (m+j) : ℝ) - g m := by
      intro m hm j
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 := key (m+j) (by omega)
        have h2 : (m:ℝ)^b ≤ ((m+j : ℕ) : ℝ)^b :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_add_right m j) hb0
        have h3 := mul_le_mul_of_nonneg_left h2 hK0.le
        rw [← add_assoc, Nat.cast_succ, add_mul, one_mul]
        linarith
    refine ⟨K / (2 * 4^b), by positivity, 2*M+2, fun n hn => ?_⟩
    have hm : M ≤ n/2 := by omega
    have hs := sum (n/2) hm (n - n/2)
    rw [show n/2 + (n - n/2) = n by omega] at hs
    have hnr : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have e1 : (n:ℝ)/2 ≤ ((n - n/2 : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - n/2) := by omega
      have : (n:ℝ) ≤ 2 * ((n - n/2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have e2 : (n:ℝ)/4 ≤ ((n/2 : ℕ) : ℝ) := by
      have : n ≤ 4 * (n/2) := by omega
      have : (n:ℝ) ≤ 4 * ((n/2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have e3 : ((n:ℝ)/4)^b ≤ ((n/2 : ℕ) : ℝ)^b := Real.rpow_le_rpow (by positivity) e2 hb0
    have e4 : (n:ℝ)/2 * (K * ((n:ℝ)/4)^b) ≤ ((n - n/2 : ℕ) : ℝ) * (K * ((n/2 : ℕ) : ℝ)^b) :=
      mul_le_mul e1 (mul_le_mul_of_nonneg_left e3 hK0.le) (by positivity) (by positivity)
    have e5 : K / (2 * 4^b) * (n:ℝ)^(b+1) = (n:ℝ)/2 * (K * ((n:ℝ)/4)^b) := by
      rw [Real.div_rpow hnr.le (by norm_num), Real.rpow_add hnr, Real.rpow_one]
      ring
    have e6 : (0:ℝ) ≤ g (n/2) := Nat.cast_nonneg _
    rw [e5]; linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 - 1/(4*r) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    have : 1/(4*r) < 1 := by rw [div_lt_one (by positivity)]; linarith
    rw [hδ]; linarith
  have quad : ∀ a : ℝ, a + δ ≤ r * a^2 + 1 := by
    intro a
    have : r * a^2 + 1 - (a + δ) = r * (a - 1/(2*r))^2 := by
      rw [hδ]; field_simp; ring
    have : 0 ≤ r * (a - 1/(2*r))^2 := by positivity
    linarith
  have iter : ∀ k : ℕ, ∃ a : ℝ, 0 ≤ a ∧ (k:ℝ) * δ ≤ a ∧ P a := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, le_rfl, by simp, 1, one_pos, 1, fun n hn => ?_⟩
      have := hpos n (by omega)
      simp only [Real.rpow_zero, mul_one]
      exact Nat.one_le_cast.mpr this
    | succ k ih =>
      obtain ⟨a, ha0, hak, hPa⟩ := ih
      refine ⟨r * a^2 + 1, by positivity, ?_, step a ha0 hPa⟩
      have := quad a
      push_cast
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((α + 1)/δ)
  obtain ⟨a, ha0, hak, c, hc, N, hN⟩ := iter k
  have hka : α + 1 ≤ a := by
    have := (div_lt_iff₀ hδ0).1 hk
    linarith
  obtain ⟨L, hL⟩ := exists_nat_gt (1/c)
  refine ⟨N + L + 1, fun n hn => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnL : (L:ℝ) ≤ n := by exact_mod_cast (show L ≤ n by omega)
  have hcn : 1 ≤ c * n := by
    have : 1/c < n := lt_of_lt_of_le hL hnL
    rw [div_lt_iff₀ hc] at this
    linarith
  have h1 := hN n (by omega)
  have h2 : (n:ℝ)^(α+1) ≤ (n:ℝ)^a := Real.rpow_le_rpow_of_exponent_le hn1 hka
  have h3 : (n:ℝ)^(α+1) = (n:ℝ)^α * n := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  have h4 : 0 ≤ (n:ℝ)^α := by positivity
  calc (n:ℝ)^α ≤ (n:ℝ)^α * (c * n) := le_mul_of_one_le_right h4 hcn
    _ = c * (n:ℝ)^(α+1) := by rw [h3]; ring
    _ ≤ c * (n:ℝ)^a := mul_le_mul_of_nonneg_left h2 hc.le
    _ ≤ _ := h1
lemma no_g (r : ℝ) (hr : 1 / 4 < r) (g : ℕ → ℕ) (hpos : ∀ n : ℕ, 0 < n → 0 < g n)
    (h : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ)) : False := by
  have hr0 : 0 < r := by linarith
  have hrne : r ≠ 0 := ne_of_gt hr0
  obtain ⟨N1, hN1⟩ := g_growth_lower r hr g hpos h ((1 / r + 1) / r)
  obtain ⟨N2, hN2pos, hN2⟩ := g_eventually_ge r hr0 g hpos h
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, N1 ≤ k ∧ N2 ≤ k := ⟨max N1 N2, le_max_left _ _, le_max_right _ _⟩
  have hkpos : 0 < k := by omega
  have hgk : k + 2 ≤ g k := hN2 k hk2
  have hgn : (k + 1) + 2 ≤ g (k + 1) := hN2 (k + 1) (by omega)
  have hup : (g (k + 2) : ℝ) ^ r ≤ (g (k + 1) : ℝ) :=
    g_growth_upper r hr0 g hpos h k hkpos hgk
  have hlow : ((g (k + 1) : ℕ) : ℝ) ^ ((1 / r + 1) / r) ≤ (g (g (k + 1)) : ℝ) :=
    hN1 (g (k + 1)) (by omega)
  have hh := h (k + 1) (by omega)
  have e2 : k + 1 + 1 = k + 2 := by omega
  rw [e2] at hh
  have hx1 : (1 : ℝ) < (g (k + 1) : ℝ) := by
    have : 1 < g (k + 1) := by omega
    exact_mod_cast this
  generalize hx : (g (k + 1) : ℝ) = x at *
  have hx0 : 0 < x := by linarith
  have h1 : (x ^ ((1 / r + 1) / r)) ^ r ≤ (g (g (k + 1)) : ℝ) ^ r :=
    Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) hlow hr0.le
  have h2 : (x ^ ((1 / r + 1) / r)) ^ r = x ^ (1 / r + 1) := by
    rw [← Real.rpow_mul hx0.le, div_mul_cancel₀ _ hrne]
  have h3 : x ^ (1 / r + 1) ≤ (g (k + 2) : ℝ) := by
    rw [← h2]; linarith
  have h4 : (x ^ (1 / r + 1)) ^ r ≤ (g (k + 2) : ℝ) ^ r :=
    Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) h3 hr0.le
  have h5 : (x ^ (1 / r + 1)) ^ r = x ^ (1 + r) := by
    rw [← Real.rpow_mul hx0.le]
    congr 1
    field_simp
  have h6 : x ^ (1 : ℝ) < x ^ (1 + r) :=
    Real.rpow_lt_rpow_of_exponent_lt hx1 (by linarith)
  rw [Real.rpow_one] at h6
  linarith

theorem putnam_2025_b6 :
    IsGreatest
      {r : ℝ | ∃ g : ℕ → ℕ, (∀ n : ℕ, 0 < n → 0 < g n) ∧
        ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ)}
      putnam_2025_b6_solution := by
  refine ⟨⟨fun m => m ^ 2, ?_, ?_⟩, ?_⟩
  · intro n hn
    exact pow_pos hn 2
  · intro n hn
    exact witness n hn
  · rintro r ⟨g, hpos, h⟩
    by_contra hlt
    push_neg at hlt
    exact no_g r hlt g hpos h

#print axioms putnam_2025_b6
