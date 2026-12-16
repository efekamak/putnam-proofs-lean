import Mathlib

def b : â„• â†’ â„¤
| 0 => 0
| n + 1 => 2 * (b n) ^ 2 + b n + 1

/--
Let $b_0 = 0$ and, for $n \ge 0$, define $b_{n+1} = 2b_n^2 + b_n + 1$.
For each $k \ge 1$, show that $b_{2^{k+1}} - 2b_{2^k}$ is divisible by $2^{2k+2}$
but not by $2^{2k+3}$.
-/
lemma b_add_sub (n m : â„•) :
    b (n + m) - b n = b m * âˆ i âˆˆ Finset.range n, (2 * (b (i + m) + b i) + 1) := by
  have h : âˆ€ k, b (k + 1) = 2 * (b k) ^ 2 + b k + 1 := fun k => rfl
  induction n with
  | zero => simp [b]
  | succ n ih =>
    rw [Finset.prod_range_succ, â† mul_assoc, â† ih,
      show n + 1 + m = (n + m) + 1 by ring, h, h]
    ring

lemma b_pow_two_val (k : â„•) (hk : 1 â‰¤ k) :
    (2 : â„¤) ^ (k + 1) âˆ£ b (2 ^ k) âˆ§ Â¬ (2 : â„¤) ^ (k + 2) âˆ£ b (2 ^ k) := by
  have par : âˆ€ n : â„•, (2:â„¤) âˆ£ b n - n := by
    intro n
    induction n with
    | zero => simp [b]
    | succ n ih =>
      have : b (n+1) - ((n+1 : â„•) : â„¤) = 2 * (b n)^2 + (b n - n) := by
        simp only [b]; push_cast; ring
      rw [this]
      exact dvd_add (dvd_mul_right _ _) ih
  induction k, hk using Nat.le_induction with
  | base =>
    have : b (2^1) = 4 := by rfl
    rw [this]; norm_num
  | succ k hk ih =>
    obtain âŸ¨âŸ¨c, hcâŸ©, hnâŸ© := ih
    have hc2 : Â¬ (2:â„¤) âˆ£ c := by
      rintro âŸ¨d, hdâŸ©
      apply hn
      exact âŸ¨d, by rw [hc, hd]; ringâŸ©
    have heven : (2:â„¤) âˆ£ ((2^k : â„•) : â„¤) := by
      push_cast
      exact dvd_pow_self 2 (by omega)
    have hP : (4:â„¤) âˆ£ (âˆ i âˆˆ Finset.range (2^k), (2 * (b (i + 2^k) + b i) + 1)) - 1 := by
      apply Finset.prod_induction _ (fun x : â„¤ => (4:â„¤) âˆ£ x - 1)
      Â· intro x y hx hy
        have : x * y - 1 = (x - 1) * y + (y - 1) := by ring
        rw [this]
        exact dvd_add (hx.mul_right _) hy
      Â· simp
      Â· intro i _
        have h1 := par (i + 2^k)
        have h2 := par i
        rw [Nat.cast_add] at h1
        have : (2:â„¤) âˆ£ b (i + 2^k) + b i := by
          have e : b (i + 2^k) + b i = (b (i + 2^k) - ((i:â„¤) + ((2^k : â„•):â„¤))) + (b i - i) + (2 * (i:â„¤) + ((2^k : â„•):â„¤)) := by ring
          rw [e]
          exact dvd_add (dvd_add h1 h2) (dvd_add (dvd_mul_right _ _) heven)
        obtain âŸ¨d, hdâŸ© := this
        exact âŸ¨d, by rw [hd]; ringâŸ©
    obtain âŸ¨t, htâŸ© := hP
    have key := b_add_sub (2^k) (2^k)
    have e2 : 2^(k+1) = 2^k + 2^k := by rw [pow_succ]; omega
    have hb : b (2^(k+1)) = 2^(k+1+1) * (c * (2*t+1)) := by
      rw [e2]
      have hP' := eq_add_of_sub_eq ht
      rw [hP'] at key
      rw [eq_add_of_sub_eq key, hc]; ring
    rw [hb]
    refine âŸ¨dvd_mul_right _ _, ?_âŸ©
    intro h
    rw [show k+1+2 = k+1+1+1 by ring, pow_succ] at h
    have h' := (mul_dvd_mul_iff_left (by positivity : (2:â„¤)^(k+1+1) â‰  0)).mp h
    rcases Int.prime_two.dvd_or_dvd h' with h3 | h3
    Â· exact hc2 h3
    Â· omega

lemma b_prod_mod (k : â„•) (hk : 1 â‰¤ k) :
    (âˆ i âˆˆ Finset.range (2 ^ k), (2 * (b (i + 2 ^ k) + b i) + 1))
      â‰¡ 1 + 2 ^ (k + 1) [ZMOD 2 ^ (k + 2)] := by
  have hshift : âˆ€ k, 1 â‰¤ k â†’ âˆ€ i, b (i + 2^k) â‰¡ b i [ZMOD 2^(k+1)] := by
    intro k hk i
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, b_add_sub]
    exact Dvd.dvd.mul_right (b_pow_two_val k hk).1 _
  have hprod : âˆ€ (n : â„¤) (f g : â„• â†’ â„¤) (m : â„•), (âˆ€ i, f i â‰¡ g i [ZMOD n]) â†’
      âˆ i âˆˆ Finset.range m, f i â‰¡ âˆ i âˆˆ Finset.range m, g i [ZMOD n] := by
    intro n f g m h
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact ih.mul (h m)
  have hP : âˆ€ k, 1 â‰¤ k â†’
      âˆ i âˆˆ Finset.range (2 ^ k), (1 + 4 * b i) â‰¡ 1 + 2 ^ (k + 1) [ZMOD 2 ^ (k + 2)] := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [show (2:â„•)^1 = 2 from rfl, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_zero]
      simp [b]
      try decide
    | succ k hk ih =>
      have h1 : âˆ i âˆˆ Finset.range (2^k), (1 + 4 * b (2^k + i)) â‰¡
          âˆ i âˆˆ Finset.range (2 ^ k), (1 + 4 * b i) [ZMOD 2^(k+1+2)] := by
        apply hprod
        intro i
        rw [add_comm (2^k) i]
        have h0 := hshift k hk i
        have h4 : 4 * b (i+2^k) â‰¡ 4 * b i [ZMOD 2^(k+1+2)] := by
          rw [Int.modEq_iff_dvd] at h0 âŠ¢
          obtain âŸ¨c, hcâŸ© := h0
          exact âŸ¨c, by rw [show (2:â„¤)^(k+1+2) = 4 * 2^(k+1) by ring]; linear_combination 4 * hcâŸ©
        exact h4.add_left 1
      rw [show (2:â„•)^(k+1) = 2^k + 2^k by ring, Finset.prod_range_add]
      refine (h1.mul_left _).trans ?_
      obtain âŸ¨t, htâŸ© := Int.modEq_iff_dvd.mp ih.symm
      have e : âˆ i âˆˆ Finset.range (2 ^ k), (1 + 4 * b i) = 1 + 2^(k+1) + 2^(k+2) * t := by
        linarith
      rw [e, Int.modEq_iff_dvd]
      obtain âŸ¨j, rflâŸ© : âˆƒ j, k = j+1 := âŸ¨k-1, by omegaâŸ©
      exact âŸ¨-(t + 2^j * (1+2*t)^2), by ringâŸ©
  refine (hprod _ _ (fun i => 1 + 4 * b i) _ ?_).trans (hP k hk)
  intro i
  have h0 := hshift k hk i
  rw [Int.modEq_iff_dvd] at h0 âŠ¢
  obtain âŸ¨c, hcâŸ© := h0
  exact âŸ¨c, by rw [show (2:â„¤)^(k+2) = 2 * 2^(k+1) by ring]; linear_combination 2 * hcâŸ©

theorem putnam_2025_a6 (k : â„•) (hk : 1 â‰¤ k) :
    (2 ^ (2 * k + 2) : â„¤) âˆ£ (b (2 ^ (k + 1)) - 2 * b (2 ^ k)) âˆ§
    Â¬((2 ^ (2 * k + 3) : â„¤) âˆ£ (b (2 ^ (k + 1)) - 2 * b (2 ^ k))) := by
  have hN : (2:â„•) ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  have hadd := b_add_sub (2 ^ k) (2 ^ k)
  rw [â† hN] at hadd
  obtain âŸ¨âŸ¨u, huâŸ©, hnotâŸ© := b_pow_two_val k hk
  obtain âŸ¨w, hwâŸ© := (b_prod_mod k hk).dvd
  set P := âˆ i âˆˆ Finset.range (2 ^ k), (2 * (b (i + 2 ^ k) + b i) + 1) with hPdef
  have e1 : b (2 ^ (k + 1)) = b (2 ^ k) + b (2 ^ k) * P := by
    linear_combination hadd
  have e2 : P = 1 + 2 ^ (k + 1) * (1 - 2 * w) := by
    linear_combination -hw
  have hD : b (2 ^ (k + 1)) - 2 * b (2 ^ k) = 2 ^ (2 * k + 2) * (u * (1 - 2 * w)) := by
    rw [e1, e2, hu]; ring
  refine âŸ¨âŸ¨u * (1 - 2 * w), hDâŸ©, ?_âŸ©
  rw [hD]
  rintro âŸ¨c, hcâŸ©
  have h2 : (2:â„¤) âˆ£ u * (1 - 2 * w) := by
    refine âŸ¨c, ?_âŸ©
    have hpos : (2:â„¤) ^ (2 * k + 2) â‰  0 := by positivity
    apply mul_left_cancelâ‚€ hpos
    rw [hc]; ring
  rcases (Int.prime_two.dvd_mul).1 h2 with h | h
  Â· apply hnot
    obtain âŸ¨v, hvâŸ© := h
    exact âŸ¨v, by rw [hu, hv]; ringâŸ©
  Â· omega

#print axioms putnam_2025_a6
