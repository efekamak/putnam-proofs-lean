import Mathlib

open Real

-- The answer below is PutnamBench's reference answer, given to the prover.
noncomputable abbrev putnam_2025_b6_solution : â„ := 1 / 4

/--
Let $\mathbb{N} = \{1, 2, 3, \ldots\}$. Find the largest real constant $r$ such that
there exists a function $g: \mathbb{N} \to \mathbb{N}$ such that
$$g(n+1) - g(n) \geq (g(g(n)))^r$$
for all $n \in \mathbb{N}$.
-/
lemma witness (n : â„•) (hn : 0 < n) :
    (((fun m : â„• => m ^ 2) ((fun m : â„• => m ^ 2) n) : â„•) : â„) ^ (1 / 4 : â„) â‰¤
      (((fun m : â„• => m ^ 2) (n + 1) : â„•) : â„) - (((fun m : â„• => m ^ 2) n : â„•) : â„) := by
  simp only []
  push_cast
  have h0 : (0 : â„) â‰¤ (n : â„) := Nat.cast_nonneg n
  have h1 : (((n : â„) ^ 2) ^ 2) = (n : â„) ^ (4 : â„•) := by ring
  have h2 : ((n : â„) ^ (4 : â„•)) ^ (1 / 4 : â„) = (n : â„) := by
    have := Real.pow_rpow_inv_natCast h0 (show (4 : â„•) â‰  0 by norm_num)
    simpa [one_div] using this
  rw [h1, h2]
  nlinarith
lemma g_strictMono (r : â„) (g : â„• â†’ â„•) (hpos : âˆ€ n : â„•, 0 < n â†’ 0 < g n)
    (h : âˆ€ n : â„•, 0 < n â†’ ((g (g n) : â„) ^ r) â‰¤ (g (n + 1) : â„) - (g n : â„))
    (m n : â„•) (hm : 0 < m) (hmn : m < n) : g m < g n := by
  have step : âˆ€ k, 0 < k â†’ g k < g (k+1) := by
    intro k hk
    have h1 := h k hk
    have h2 : 0 < g (g k) := hpos _ (hpos k hk)
    have h3 : (0:â„) < (g (g k) : â„) := by exact_mod_cast h2
    have h4 : 0 < (g (g k) : â„) ^ r := Real.rpow_pos_of_pos h3 r
    have : (g k : â„) < (g (k+1) : â„) := by linarith
    exact_mod_cast this
  have key : âˆ€ j, m + 1 â‰¤ j â†’ g m < g j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact step m hm
    | succ k hk ih => exact lt_trans ih (step k (by omega))
  exact key n hmn
lemma g_eventually_ge (r : â„) (hr : 0 < r) (g : â„• â†’ â„•) (hpos : âˆ€ n : â„•, 0 < n â†’ 0 < g n)
    (h : âˆ€ n : â„•, 0 < n â†’ ((g (g n) : â„) ^ r) â‰¤ (g (n + 1) : â„) - (g n : â„)) :
    âˆƒ N : â„•, 0 < N âˆ§ âˆ€ n, N â‰¤ n â†’ n + 2 â‰¤ g n := by
  have mono := g_strictMono r g hpos h
  have step : âˆ€ n, 0 < n â†’ g n + 1 â‰¤ g (n+1) := fun n hn => mono n (n+1) hn (by omega)
  have gap : âˆ€ m n, 0 < m â†’ m â‰¤ n â†’ g m + (n - m) â‰¤ g n := by
    intro m n hm hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have := step k (by omega)
      omega
  have ge : âˆ€ n, 0 < n â†’ n â‰¤ g n := by
    intro n hn
    have h1 := gap 1 n one_pos hn
    have h2 := hpos 1 one_pos
    omega
  by_contra hc
  push_neg at hc
  have ub : âˆ€ m, 0 < m â†’ g m â‰¤ m + 1 := by
    intro m hm
    obtain âŸ¨n, h1, h2âŸ© := hc m hm
    have := gap m n hm h1
    omega
  obtain âŸ¨k, hkâŸ© := exists_nat_gt ((2:â„) ^ (1/r))
  have hn : 0 < k + 1 := Nat.succ_pos k
  have gg : k + 1 â‰¤ g (g (k+1)) := le_trans (ge _ hn) (ge _ (hpos _ hn))
  have h0 : (0:â„) â‰¤ (2:â„) ^ (1/r) := by positivity
  have hk' : (2:â„) ^ (1/r) < ((k+1 : â„•) : â„) := by
    push_cast
    linarith
  have e : ((2:â„) ^ (1/r)) ^ r = 2 := by
    rw [â† Real.rpow_mul (by norm_num), one_div_mul_cancel hr.ne', Real.rpow_one]
  have h3 : (2:â„) < ((k+1 : â„•) : â„) ^ r := by
    have := Real.rpow_lt_rpow h0 hk' hr
    rwa [e] at this
  have h4 : ((k+1 : â„•) : â„) ^ r â‰¤ (g (g (k+1)) : â„) ^ r :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast gg) hr.le
  have h5 := h (k+1) hn
  have h6 : g (k+1+1) â‰¤ g (k+1) + 2 := by
    have := ub (k+1+1) (by omega)
    have := ge (k+1) hn
    omega
  have h7 : (g (k+1+1) : â„) â‰¤ (g (k+1) : â„) + 2 := by exact_mod_cast h6
  linarith
lemma g_growth_upper (r : â„) (hr : 0 < r) (g : â„• â†’ â„•) (hpos : âˆ€ n : â„•, 0 < n â†’ 0 < g n)
    (h : âˆ€ n : â„•, 0 < n â†’ ((g (g n) : â„) ^ r) â‰¤ (g (n + 1) : â„) - (g n : â„))
    (n : â„•) (hn : 0 < n) (hg : n + 2 â‰¤ g n) :
    (g (n + 2) : â„) ^ r â‰¤ (g (n + 1) : â„) := by
  have hmono : g (n + 2) â‰¤ g (g n) := by
    rcases eq_or_lt_of_le hg with heq | hlt
    Â· exact le_of_eq (congrArg g heq)
    Â· exact (g_strictMono r g hpos h (n + 2) (g n) (by omega) hlt).le
  have hcast : (g (n + 2) : â„) â‰¤ (g (g n) : â„) := by exact_mod_cast hmono
  have h1 : (g (n + 2) : â„) ^ r â‰¤ (g (g n) : â„) ^ r :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hcast hr.le
  have h2 := h n hn
  have h3 : (0 : â„) â‰¤ (g n : â„) := Nat.cast_nonneg _
  linarith
lemma g_growth_lower (r : â„) (hr : 1 / 4 < r) (g : â„• â†’ â„•) (hpos : âˆ€ n : â„•, 0 < n â†’ 0 < g n)
    (h : âˆ€ n : â„•, 0 < n â†’ ((g (g n) : â„) ^ r) â‰¤ (g (n + 1) : â„) - (g n : â„))
    (Î± : â„) : âˆƒ N : â„•, âˆ€ n, N â‰¤ n â†’ (n : â„) ^ Î± â‰¤ (g n : â„) := by
  have hr0 : 0 < r := by linarith
  obtain âŸ¨N0, hN0pos, hN0âŸ© := g_eventually_ge r hr0 g hpos h
  let P : â„ â†’ Prop := fun a => âˆƒ c : â„, 0 < c âˆ§ âˆƒ N : â„•, âˆ€ n : â„•, N â‰¤ n â†’ c * (n:â„) ^ a â‰¤ (g n : â„)
  have step : âˆ€ a : â„, 0 â‰¤ a â†’ P a â†’ P (r * a^2 + 1) := by
    rintro a ha âŸ¨c, hc, N, hNâŸ©
    obtain âŸ¨b, hbâŸ© : âˆƒ b, b = r * a^2 := âŸ¨_, rflâŸ©
    suffices P (b + 1) by rwa [â† hb]
    have hb0 : 0 â‰¤ b := by rw [hb]; positivity
    have hca : 0 < c ^ a := Real.rpow_pos_of_pos hc a
    obtain âŸ¨K, hKâŸ© : âˆƒ K, K = (c * c ^ a) ^ r := âŸ¨_, rflâŸ©
    have hK0 : 0 < K := by rw [hK]; positivity
    obtain âŸ¨M, hMâŸ© : âˆƒ M, M = N + N0 + 1 := âŸ¨_, rflâŸ©
    have key : âˆ€ n : â„•, M â‰¤ n â†’ K * (n:â„)^b â‰¤ (g (n+1) : â„) - g n := by
      intro n hn
      have hn1 : 0 < n := by omega
      have hnr : (0:â„) < n := by exact_mod_cast hn1
      have h1 := hN0 n (by omega)
      have h2 := hN (g n) (by omega)
      have h3 := hN n (by omega)
      have h4 : (c * (n:â„)^a)^a â‰¤ ((g n : â„•) : â„)^a :=
        Real.rpow_le_rpow (by positivity) h3 ha
      have h5 : c * c^a * (n:â„)^(a*a) â‰¤ (g (g n) : â„) := by
        rw [Real.mul_rpow hc.le (by positivity), â† Real.rpow_mul hnr.le] at h4
        calc c * c^a * (n:â„)^(a*a) = c * (c^a * (n:â„)^(a*a)) := by ring
          _ â‰¤ c * ((g n : â„•) : â„)^a := mul_le_mul_of_nonneg_left h4 hc.le
          _ â‰¤ _ := h2
      have h6 := Real.rpow_le_rpow (by positivity) h5 hr0.le
      have h7 : (c * c^a * (n:â„)^(a*a))^r = K * (n:â„)^b := by
        rw [Real.mul_rpow (by positivity) (by positivity), â† Real.rpow_mul hnr.le,
          show a*a*r = b by rw [hb]; ring, hK]
      rw [h7] at h6
      exact h6.trans (h n hn1)
    have sum : âˆ€ m : â„•, M â‰¤ m â†’ âˆ€ j : â„•, (j:â„) * (K * (m:â„)^b) â‰¤ (g (m+j) : â„) - g m := by
      intro m hm j
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 := key (m+j) (by omega)
        have h2 : (m:â„)^b â‰¤ ((m+j : â„•) : â„)^b :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_add_right m j) hb0
        have h3 := mul_le_mul_of_nonneg_left h2 hK0.le
        rw [â† add_assoc, Nat.cast_succ, add_mul, one_mul]
        linarith
    refine âŸ¨K / (2 * 4^b), by positivity, 2*M+2, fun n hn => ?_âŸ©
    have hm : M â‰¤ n/2 := by omega
    have hs := sum (n/2) hm (n - n/2)
    rw [show n/2 + (n - n/2) = n by omega] at hs
    have hnr : (0:â„) < n := by exact_mod_cast (show 0 < n by omega)
    have e1 : (n:â„)/2 â‰¤ ((n - n/2 : â„•) : â„) := by
      have : n â‰¤ 2 * (n - n/2) := by omega
      have : (n:â„) â‰¤ 2 * ((n - n/2 : â„•) : â„) := by exact_mod_cast this
      linarith
    have e2 : (n:â„)/4 â‰¤ ((n/2 : â„•) : â„) := by
      have : n â‰¤ 4 * (n/2) := by omega
      have : (n:â„) â‰¤ 4 * ((n/2 : â„•) : â„) := by exact_mod_cast this
      linarith
    have e3 : ((n:â„)/4)^b â‰¤ ((n/2 : â„•) : â„)^b := Real.rpow_le_rpow (by positivity) e2 hb0
    have e4 : (n:â„)/2 * (K * ((n:â„)/4)^b) â‰¤ ((n - n/2 : â„•) : â„) * (K * ((n/2 : â„•) : â„)^b) :=
      mul_le_mul e1 (mul_le_mul_of_nonneg_left e3 hK0.le) (by positivity) (by positivity)
    have e5 : K / (2 * 4^b) * (n:â„)^(b+1) = (n:â„)/2 * (K * ((n:â„)/4)^b) := by
      rw [Real.div_rpow hnr.le (by norm_num), Real.rpow_add hnr, Real.rpow_one]
      ring
    have e6 : (0:â„) â‰¤ g (n/2) := Nat.cast_nonneg _
    rw [e5]; linarith
  obtain âŸ¨Î´, hÎ´âŸ© : âˆƒ Î´ : â„, Î´ = 1 - 1/(4*r) := âŸ¨_, rflâŸ©
  have hÎ´0 : 0 < Î´ := by
    have : 1/(4*r) < 1 := by rw [div_lt_one (by positivity)]; linarith
    rw [hÎ´]; linarith
  have quad : âˆ€ a : â„, a + Î´ â‰¤ r * a^2 + 1 := by
    intro a
    have : r * a^2 + 1 - (a + Î´) = r * (a - 1/(2*r))^2 := by
      rw [hÎ´]; field_simp; ring
    have : 0 â‰¤ r * (a - 1/(2*r))^2 := by positivity
    linarith
  have iter : âˆ€ k : â„•, âˆƒ a : â„, 0 â‰¤ a âˆ§ (k:â„) * Î´ â‰¤ a âˆ§ P a := by
    intro k
    induction k with
    | zero =>
      refine âŸ¨0, le_rfl, by simp, 1, one_pos, 1, fun n hn => ?_âŸ©
      have := hpos n (by omega)
      simp only [Real.rpow_zero, mul_one]
      exact Nat.one_le_cast.mpr this
    | succ k ih =>
      obtain âŸ¨a, ha0, hak, hPaâŸ© := ih
      refine âŸ¨r * a^2 + 1, by positivity, ?_, step a ha0 hPaâŸ©
      have := quad a
      push_cast
      linarith
  obtain âŸ¨k, hkâŸ© := exists_nat_gt ((Î± + 1)/Î´)
  obtain âŸ¨a, ha0, hak, c, hc, N, hNâŸ© := iter k
  have hka : Î± + 1 â‰¤ a := by
    have := (div_lt_iffâ‚€ hÎ´0).1 hk
    linarith
  obtain âŸ¨L, hLâŸ© := exists_nat_gt (1/c)
  refine âŸ¨N + L + 1, fun n hn => ?_âŸ©
  have hn1 : (1:â„) â‰¤ n := by exact_mod_cast (show 1 â‰¤ n by omega)
  have hnL : (L:â„) â‰¤ n := by exact_mod_cast (show L â‰¤ n by omega)
  have hcn : 1 â‰¤ c * n := by
    have : 1/c < n := lt_of_lt_of_le hL hnL
    rw [div_lt_iffâ‚€ hc] at this
    linarith
  have h1 := hN n (by omega)
  have h2 : (n:â„)^(Î±+1) â‰¤ (n:â„)^a := Real.rpow_le_rpow_of_exponent_le hn1 hka
  have h3 : (n:â„)^(Î±+1) = (n:â„)^Î± * n := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  have h4 : 0 â‰¤ (n:â„)^Î± := by positivity
  calc (n:â„)^Î± â‰¤ (n:â„)^Î± * (c * n) := le_mul_of_one_le_right h4 hcn
    _ = c * (n:â„)^(Î±+1) := by rw [h3]; ring
    _ â‰¤ c * (n:â„)^a := mul_le_mul_of_nonneg_left h2 hc.le
    _ â‰¤ _ := h1
lemma no_g (r : â„) (hr : 1 / 4 < r) (g : â„• â†’ â„•) (hpos : âˆ€ n : â„•, 0 < n â†’ 0 < g n)
    (h : âˆ€ n : â„•, 0 < n â†’ ((g (g n) : â„) ^ r) â‰¤ (g (n + 1) : â„) - (g n : â„)) : False := by
  have hr0 : 0 < r := by linarith
  have hrne : r â‰  0 := ne_of_gt hr0
  obtain âŸ¨N1, hN1âŸ© := g_growth_lower r hr g hpos h ((1 / r + 1) / r)
  obtain âŸ¨N2, hN2pos, hN2âŸ© := g_eventually_ge r hr0 g hpos h
  obtain âŸ¨k, hk1, hk2âŸ© : âˆƒ k : â„•, N1 â‰¤ k âˆ§ N2 â‰¤ k := âŸ¨max N1 N2, le_max_left _ _, le_max_right _ _âŸ©
  have hkpos : 0 < k := by omega
  have hgk : k + 2 â‰¤ g k := hN2 k hk2
  have hgn : (k + 1) + 2 â‰¤ g (k + 1) := hN2 (k + 1) (by omega)
  have hup : (g (k + 2) : â„) ^ r â‰¤ (g (k + 1) : â„) :=
    g_growth_upper r hr0 g hpos h k hkpos hgk
  have hlow : ((g (k + 1) : â„•) : â„) ^ ((1 / r + 1) / r) â‰¤ (g (g (k + 1)) : â„) :=
    hN1 (g (k + 1)) (by omega)
  have hh := h (k + 1) (by omega)
  have e2 : k + 1 + 1 = k + 2 := by omega
  rw [e2] at hh
  have hx1 : (1 : â„) < (g (k + 1) : â„) := by
    have : 1 < g (k + 1) := by omega
    exact_mod_cast this
  generalize hx : (g (k + 1) : â„) = x at *
  have hx0 : 0 < x := by linarith
  have h1 : (x ^ ((1 / r + 1) / r)) ^ r â‰¤ (g (g (k + 1)) : â„) ^ r :=
    Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) hlow hr0.le
  have h2 : (x ^ ((1 / r + 1) / r)) ^ r = x ^ (1 / r + 1) := by
    rw [â† Real.rpow_mul hx0.le, div_mul_cancelâ‚€ _ hrne]
  have h3 : x ^ (1 / r + 1) â‰¤ (g (k + 2) : â„) := by
    rw [â† h2]; linarith
  have h4 : (x ^ (1 / r + 1)) ^ r â‰¤ (g (k + 2) : â„) ^ r :=
    Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) h3 hr0.le
  have h5 : (x ^ (1 / r + 1)) ^ r = x ^ (1 + r) := by
    rw [â† Real.rpow_mul hx0.le]
    congr 1
    field_simp
  have h6 : x ^ (1 : â„) < x ^ (1 + r) :=
    Real.rpow_lt_rpow_of_exponent_lt hx1 (by linarith)
  rw [Real.rpow_one] at h6
  linarith

theorem putnam_2025_b6 :
    IsGreatest
      {r : â„ | âˆƒ g : â„• â†’ â„•, (âˆ€ n : â„•, 0 < n â†’ 0 < g n) âˆ§
        âˆ€ n : â„•, 0 < n â†’ ((g (g n) : â„) ^ r) â‰¤ (g (n + 1) : â„) - (g n : â„)}
      putnam_2025_b6_solution := by
  refine âŸ¨âŸ¨fun m => m ^ 2, ?_, ?_âŸ©, ?_âŸ©
  Â· intro n hn
    exact pow_pos hn 2
  Â· intro n hn
    exact witness n hn
  Â· rintro r âŸ¨g, hpos, hâŸ©
    by_contra hlt
    push_neg at hlt
    exact no_g r hlt g hpos h

#print axioms putnam_2025_b6
