import Mathlib

/--
Let $m_0$ and $n_0$ be distinct positive integers. For every positive integer $k$,
define $m_k$ and $n_k$ to be the relatively prime positive integers such that
$$\frac{m_k}{n_k} = \frac{2m_{k-1} + 1}{2n_{k-1} + 1}.$$
Prove that $2m_k + 1$ and $2n_k + 1$ are relatively prime for all but finitely many
positive integers $k$.
-/
lemma step_nat (a b c d : â„•) (hc : 0 < c) (hd : 0 < d) (hcd : Nat.Coprime c d)
    (hb : 0 < b) (h : (c : â„š) / (d : â„š) = (a : â„š) / (b : â„š)) :
    a = Nat.gcd a b * c âˆ§ b = Nat.gcd a b * d := by
  have h1 : c * b = a * d := by
    have hd' : (d:â„š) â‰  0 := by positivity
    have hb' : (b:â„š) â‰  0 := by positivity
    rw [div_eq_div_iff hd' hb'] at h
    exact_mod_cast h
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_right _ hb
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  obtain âŸ¨a', ha'âŸ© := Nat.gcd_dvd_left a b
  obtain âŸ¨b', hb'âŸ© := Nat.gcd_dvd_right a b
  have e1 : a / Nat.gcd a b = a' := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)]
    exact ha'
  have e2 : b / Nat.gcd a b = b' := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
    exact hb'
  rw [e1, e2] at hcop
  generalize Nat.gcd a b = g at *
  have h2 : c * b' = a' * d := by
    rw [ha', hb'] at h1
    apply Nat.eq_of_mul_eq_mul_left hg
    linarith [h1]
  have d1 : c âˆ£ a' := Nat.Coprime.dvd_of_dvd_mul_right hcd âŸ¨b', h2.symmâŸ©
  have d2 : a' âˆ£ c := Nat.Coprime.dvd_of_dvd_mul_right hcop (Dvd.intro d h2.symm)
  have e3 : a' = c := Nat.dvd_antisymm d2 d1
  subst e3
  have e4 : b' = d := by
    apply Nat.eq_of_mul_eq_mul_left hc
    have : a' * b' = a' * d := h2
    exact this
  subst e4
  exact âŸ¨ha', hb'âŸ©

lemma odd_gcd (a b : â„•) : Odd (Nat.gcd (2 * a + 1) (2 * b + 1)) := by
  exact Odd.of_dvd_nat âŸ¨a, rflâŸ© (Nat.gcd_dvd_left _ _)

lemma prod_dvd (g : â„• â†’ â„•) (D : â„• â†’ â„¤) (hodd : âˆ€ k, Odd (g k))
    (hrec : âˆ€ k, D (k + 1) * (g k : â„¤) = 2 * D k) (k : â„•) :
    (âˆ j âˆˆ Finset.range k, g j) âˆ£ (D 0).natAbs := by
  have key : âˆ€ k, D k * ((âˆ j âˆˆ Finset.range k, g j : â„•) : â„¤) = 2 ^ k * D 0 := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Nat.cast_mul]
      calc D (n+1) * (((âˆ j âˆˆ Finset.range n, g j : â„•) : â„¤) * (g n : â„¤))
          = (D (n+1) * (g n : â„¤)) * ((âˆ j âˆˆ Finset.range n, g j : â„•) : â„¤) := by ring
        _ = 2 * (D n * ((âˆ j âˆˆ Finset.range n, g j : â„•) : â„¤)) := by rw [hrec]; ring
        _ = 2 ^ (n+1) * D 0 := by rw [ih]; ring
  have hP : âˆ€ k, Odd (âˆ j âˆˆ Finset.range k, g j) := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ]
      exact ih.mul (hodd n)
  have hcop2 : Nat.Coprime 2 (âˆ j âˆˆ Finset.range k, g j) := by
    apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
    have := Nat.odd_iff.mp (hP k)
    intro h
    omega
  have hcop : Nat.Coprime (âˆ j âˆˆ Finset.range k, g j) (2 ^ k) :=
    Nat.Coprime.pow_right k hcop2.symm
  have h := congrArg Int.natAbs (key k)
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] at h
  have h2 : (âˆ j âˆˆ Finset.range k, g j) âˆ£ 2 ^ k * (D 0).natAbs := by
    refine âŸ¨(D k).natAbs, ?_âŸ©
    have : (Int.natAbs 2) = 2 := rfl
    rw [this] at h
    rw [â† h]; ring
  exact hcop.dvd_of_dvd_mul_left h2

lemma finite_of_prod_bound (g : â„• â†’ â„•) (B : â„•) (hpos : âˆ€ j, 0 < g j)
    (hbound : âˆ€ k, âˆ j âˆˆ Finset.range k, g j â‰¤ B) :
    {k | g k â‰  1}.Finite := by
  by_contra hinf
  obtain âŸ¨t, hts, htcâŸ© := Set.Infinite.exists_subset_card_eq hinf (B+1)
  set N := t.sup id + 1 with hN
  have hsub : t âŠ† (Finset.range N).filter (fun j => g j â‰  1) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range]
    refine âŸ¨?_, hts hxâŸ©
    have : x â‰¤ t.sup id := Finset.le_sup (f := id) hx
    omega
  have hcard := Finset.card_le_card hsub
  have h1 : âˆ j âˆˆ Finset.range N, (if g j â‰  1 then 2 else 1)
      â‰¤ âˆ j âˆˆ Finset.range N, g j := by
    gcongr with j hj
    by_cases h : g j â‰  1
    Â· rw [if_pos h]
      have := hpos j
      omega
    Â· rw [if_neg h]
      exact hpos j
  have h2 : âˆ j âˆˆ Finset.range N, (if g j â‰  1 then 2 else 1)
      = 2 ^ ((Finset.range N).filter (fun j => g j â‰  1)).card := by
    rw [Finset.prod_ite]
    simp
  have h3 : 2 ^ (B+1) â‰¤ 2 ^ ((Finset.range N).filter (fun j => g j â‰  1)).card :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 := hbound N
  have h5 : âˆ€ n : â„•, n < 2 ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  have h6 := h5 B
  have h7 : 2 ^ (B+1) = 2 * 2 ^ B := by rw [pow_succ]; ring
  omega

theorem putnam_2025_a1
  (m n : â„• â†’ â„•)
  (hm : âˆ€ k : â„•, 0 < m k)
  (hn : âˆ€ k : â„•, 0 < n k)
  (h_distinct : m 0 â‰  n 0)
  (h_coprime : âˆ€ k : â„•, 0 < k â†’ Nat.Coprime (m k) (n k))
  (h_recurrence : âˆ€ k : â„•,
    (m (k + 1) : â„š) / (n (k + 1) : â„š) = (2 * (m k : â„š) + 1) / (2 * (n k : â„š) + 1)) :
  {k : â„• | Â¬Nat.Coprime (2 * m k + 1) (2 * n k + 1)}.Finite := by
  have hstep : âˆ€ k, ((m (k + 1) : â„¤) - n (k + 1)) *
      ((Nat.gcd (2 * m k + 1) (2 * n k + 1) : â„•) : â„¤) = 2 * ((m k : â„¤) - n k) := by
    intro k
    obtain âŸ¨h1, h2âŸ© := step_nat (2 * m k + 1) (2 * n k + 1) (m (k + 1)) (n (k + 1))
      (hm _) (hn _) (h_coprime _ (Nat.succ_pos k)) (by omega)
      (by push_cast; exact h_recurrence k)
    generalize Nat.gcd (2 * m k + 1) (2 * n k + 1) = G at h1 h2 âŠ¢
    have e1 : (2 * (m k : â„¤) + 1) = (G : â„¤) * (m (k + 1) : â„¤) := by exact_mod_cast h1
    have e2 : (2 * (n k : â„¤) + 1) = (G : â„¤) * (n (k + 1) : â„¤) := by exact_mod_cast h2
    linear_combination e2 - e1
  have hD0 : ((m 0 : â„¤) - n 0) â‰  0 := by
    intro h; apply h_distinct; omega
  have hpos : 0 < ((m 0 : â„¤) - n 0).natAbs := Int.natAbs_pos.mpr hD0
  have hfin := finite_of_prod_bound (fun k => Nat.gcd (2 * m k + 1) (2 * n k + 1))
    ((m 0 : â„¤) - n 0).natAbs (fun j => (odd_gcd _ _).pos)
    (fun k => Nat.le_of_dvd hpos
      (prod_dvd (fun k => Nat.gcd (2 * m k + 1) (2 * n k + 1))
        (fun k => (m k : â„¤) - n k) (fun k => odd_gcd _ _) hstep k))
  refine hfin.subset ?_
  intro k hk
  exact hk

#print axioms putnam_2025_a1
