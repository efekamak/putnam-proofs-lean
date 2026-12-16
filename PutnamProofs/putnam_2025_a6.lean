import Mathlib

def b : ℕ → ℤ
| 0 => 0
| n + 1 => 2 * (b n) ^ 2 + b n + 1

/--
Let $b_0 = 0$ and, for $n \ge 0$, define $b_{n+1} = 2b_n^2 + b_n + 1$.
For each $k \ge 1$, show that $b_{2^{k+1}} - 2b_{2^k}$ is divisible by $2^{2k+2}$
but not by $2^{2k+3}$.
-/
lemma b_add_sub (n m : ℕ) :
    b (n + m) - b n = b m * ∏ i ∈ Finset.range n, (2 * (b (i + m) + b i) + 1) := by
  have h : ∀ k, b (k + 1) = 2 * (b k) ^ 2 + b k + 1 := fun k => rfl
  induction n with
  | zero => simp [b]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih,
      show n + 1 + m = (n + m) + 1 by ring, h, h]
    ring

lemma b_pow_two_val (k : ℕ) (hk : 1 ≤ k) :
    (2 : ℤ) ^ (k + 1) ∣ b (2 ^ k) ∧ ¬ (2 : ℤ) ^ (k + 2) ∣ b (2 ^ k) := by
  have par : ∀ n : ℕ, (2:ℤ) ∣ b n - n := by
    intro n
    induction n with
    | zero => simp [b]
    | succ n ih =>
      have : b (n+1) - ((n+1 : ℕ) : ℤ) = 2 * (b n)^2 + (b n - n) := by
        simp only [b]; push_cast; ring
      rw [this]
      exact dvd_add (dvd_mul_right _ _) ih
  induction k, hk using Nat.le_induction with
  | base =>
    have : b (2^1) = 4 := by rfl
    rw [this]; norm_num
  | succ k hk ih =>
    obtain ⟨⟨c, hc⟩, hn⟩ := ih
    have hc2 : ¬ (2:ℤ) ∣ c := by
      rintro ⟨d, hd⟩
      apply hn
      exact ⟨d, by rw [hc, hd]; ring⟩
    have heven : (2:ℤ) ∣ ((2^k : ℕ) : ℤ) := by
      push_cast
      exact dvd_pow_self 2 (by omega)
    have hP : (4:ℤ) ∣ (∏ i ∈ Finset.range (2^k), (2 * (b (i + 2^k) + b i) + 1)) - 1 := by
      apply Finset.prod_induction _ (fun x : ℤ => (4:ℤ) ∣ x - 1)
      · intro x y hx hy
        have : x * y - 1 = (x - 1) * y + (y - 1) := by ring
        rw [this]
        exact dvd_add (hx.mul_right _) hy
      · simp
      · intro i _
        have h1 := par (i + 2^k)
        have h2 := par i
        rw [Nat.cast_add] at h1
        have : (2:ℤ) ∣ b (i + 2^k) + b i := by
          have e : b (i + 2^k) + b i = (b (i + 2^k) - ((i:ℤ) + ((2^k : ℕ):ℤ))) + (b i - i) + (2 * (i:ℤ) + ((2^k : ℕ):ℤ)) := by ring
          rw [e]
          exact dvd_add (dvd_add h1 h2) (dvd_add (dvd_mul_right _ _) heven)
        obtain ⟨d, hd⟩ := this
        exact ⟨d, by rw [hd]; ring⟩
    obtain ⟨t, ht⟩ := hP
    have key := b_add_sub (2^k) (2^k)
    have e2 : 2^(k+1) = 2^k + 2^k := by rw [pow_succ]; omega
    have hb : b (2^(k+1)) = 2^(k+1+1) * (c * (2*t+1)) := by
      rw [e2]
      have hP' := eq_add_of_sub_eq ht
      rw [hP'] at key
      rw [eq_add_of_sub_eq key, hc]; ring
    rw [hb]
    refine ⟨dvd_mul_right _ _, ?_⟩
    intro h
    rw [show k+1+2 = k+1+1+1 by ring, pow_succ] at h
    have h' := (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^(k+1+1) ≠ 0)).mp h
    rcases Int.prime_two.dvd_or_dvd h' with h3 | h3
    · exact hc2 h3
    · omega

lemma b_prod_mod (k : ℕ) (hk : 1 ≤ k) :
    (∏ i ∈ Finset.range (2 ^ k), (2 * (b (i + 2 ^ k) + b i) + 1))
      ≡ 1 + 2 ^ (k + 1) [ZMOD 2 ^ (k + 2)] := by
  have hshift : ∀ k, 1 ≤ k → ∀ i, b (i + 2^k) ≡ b i [ZMOD 2^(k+1)] := by
    intro k hk i
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, b_add_sub]
    exact Dvd.dvd.mul_right (b_pow_two_val k hk).1 _
  have hprod : ∀ (n : ℤ) (f g : ℕ → ℤ) (m : ℕ), (∀ i, f i ≡ g i [ZMOD n]) →
      ∏ i ∈ Finset.range m, f i ≡ ∏ i ∈ Finset.range m, g i [ZMOD n] := by
    intro n f g m h
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact ih.mul (h m)
  have hP : ∀ k, 1 ≤ k →
      ∏ i ∈ Finset.range (2 ^ k), (1 + 4 * b i) ≡ 1 + 2 ^ (k + 1) [ZMOD 2 ^ (k + 2)] := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [show (2:ℕ)^1 = 2 from rfl, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_zero]
      simp [b]
      try decide
    | succ k hk ih =>
      have h1 : ∏ i ∈ Finset.range (2^k), (1 + 4 * b (2^k + i)) ≡
          ∏ i ∈ Finset.range (2 ^ k), (1 + 4 * b i) [ZMOD 2^(k+1+2)] := by
        apply hprod
        intro i
        rw [add_comm (2^k) i]
        have h0 := hshift k hk i
        have h4 : 4 * b (i+2^k) ≡ 4 * b i [ZMOD 2^(k+1+2)] := by
          rw [Int.modEq_iff_dvd] at h0 ⊢
          obtain ⟨c, hc⟩ := h0
          exact ⟨c, by rw [show (2:ℤ)^(k+1+2) = 4 * 2^(k+1) by ring]; linear_combination 4 * hc⟩
        exact h4.add_left 1
      rw [show (2:ℕ)^(k+1) = 2^k + 2^k by ring, Finset.prod_range_add]
      refine (h1.mul_left _).trans ?_
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp ih.symm
      have e : ∏ i ∈ Finset.range (2 ^ k), (1 + 4 * b i) = 1 + 2^(k+1) + 2^(k+2) * t := by
        linarith
      rw [e, Int.modEq_iff_dvd]
      obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
      exact ⟨-(t + 2^j * (1+2*t)^2), by ring⟩
  refine (hprod _ _ (fun i => 1 + 4 * b i) _ ?_).trans (hP k hk)
  intro i
  have h0 := hshift k hk i
  rw [Int.modEq_iff_dvd] at h0 ⊢
  obtain ⟨c, hc⟩ := h0
  exact ⟨c, by rw [show (2:ℤ)^(k+2) = 2 * 2^(k+1) by ring]; linear_combination 2 * hc⟩

theorem putnam_2025_a6 (k : ℕ) (hk : 1 ≤ k) :
    (2 ^ (2 * k + 2) : ℤ) ∣ (b (2 ^ (k + 1)) - 2 * b (2 ^ k)) ∧
    ¬((2 ^ (2 * k + 3) : ℤ) ∣ (b (2 ^ (k + 1)) - 2 * b (2 ^ k))) := by
  have hN : (2:ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  have hadd := b_add_sub (2 ^ k) (2 ^ k)
  rw [← hN] at hadd
  obtain ⟨⟨u, hu⟩, hnot⟩ := b_pow_two_val k hk
  obtain ⟨w, hw⟩ := (b_prod_mod k hk).dvd
  set P := ∏ i ∈ Finset.range (2 ^ k), (2 * (b (i + 2 ^ k) + b i) + 1) with hPdef
  have e1 : b (2 ^ (k + 1)) = b (2 ^ k) + b (2 ^ k) * P := by
    linear_combination hadd
  have e2 : P = 1 + 2 ^ (k + 1) * (1 - 2 * w) := by
    linear_combination -hw
  have hD : b (2 ^ (k + 1)) - 2 * b (2 ^ k) = 2 ^ (2 * k + 2) * (u * (1 - 2 * w)) := by
    rw [e1, e2, hu]; ring
  refine ⟨⟨u * (1 - 2 * w), hD⟩, ?_⟩
  rw [hD]
  rintro ⟨c, hc⟩
  have h2 : (2:ℤ) ∣ u * (1 - 2 * w) := by
    refine ⟨c, ?_⟩
    have hpos : (2:ℤ) ^ (2 * k + 2) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos
    rw [hc]; ring
  rcases (Int.prime_two.dvd_mul).1 h2 with h | h
  · apply hnot
    obtain ⟨v, hv⟩ := h
    exact ⟨v, by rw [hu, hv]; ring⟩
  · omega

#print axioms putnam_2025_a6
