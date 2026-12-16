import Mathlib

open Finset

-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2025_b3_solution : Prop := True

/--
Suppose $S$ is a nonempty set of positive integers with the property that if $n$ is in $S$,
then every positive divisor of $2025^n - 15^n$ is in $S$. Must $S$ contain all positive integers?
-/
lemma factor_eq (k : ℕ) : 2025 ^ k - 15 ^ k = 15 ^ k * (135 ^ k - 1) := by
  have h : (2025:ℕ)^k = 15^k * 135^k := by
    rw [← mul_pow] <;> norm_num
  rw [h, Nat.mul_sub_one]

lemma pow_dvd_fifteen_pow (a b k : ℕ) (ha : a ≤ k) (hb : b ≤ k) :
    3 ^ a * 5 ^ b ∣ 15 ^ k := by
  have h : (15:ℕ) ^ k = 3 ^ k * 5 ^ k := by
    rw [← mul_pow] <;> norm_num
  rw [h]
  exact mul_dvd_mul (pow_dvd_pow 3 ha) (pow_dvd_pow 5 hb)

lemma coprime_dvd_135 (c t : ℕ) (hc : Nat.Coprime c 15) :
    c ∣ 135 ^ (Nat.totient c * t) - 1 := by
  have h15 : Nat.Coprime (15 ^ 3) c := Nat.Coprime.pow_left 3 hc.symm
  have h : Nat.Coprime 135 c :=
    Nat.Coprime.coprime_dvd_left (by norm_num) h15
  have h2 : 135 ^ Nat.totient c ≡ 1 [MOD c] := Nat.ModEq.pow_totient h
  have h3 : 135 ^ (Nat.totient c * t) ≡ 1 [MOD c] := by
    have := h2.pow t
    rwa [one_pow, ← pow_mul] at this
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).mp h3.symm

lemma decomp (n : ℕ) (hn : 0 < n) :
    ∃ a b c : ℕ, Nat.Coprime c 15 ∧ n = 3 ^ a * 5 ^ b * c := by
  obtain ⟨a, m, h3, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 3 (by norm_num)
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
    omega
  obtain ⟨b, c, h5, hc⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 5 (by norm_num)
  refine ⟨a, b, c, ?_, ?_⟩
  · have h3c : ¬ 3 ∣ c := fun h => h3 (by rw [hc]; exact dvd_mul_of_dvd_right h _)
    have c3 : Nat.Coprime c 3 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3c).symm
    have c5 : Nat.Coprime c 5 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 h5).symm
    have : Nat.Coprime c (3 * 5) := Nat.Coprime.mul_right c3 c5
    simpa using this
  · rw [hm, hc, mul_assoc]

lemma key (a b c : ℕ) (hc : Nat.Coprime c 15) (hn : 2 ≤ 3 ^ a * 5 ^ b * c) :
    ∃ k : ℕ, 0 < k ∧ k < 3 ^ a * 5 ^ b * c ∧
      3 ^ a * 5 ^ b * c ∣ 2025 ^ k - 15 ^ k := by
  have hdiv : ∀ t, a ≤ Nat.totient c * t → b ≤ Nat.totient c * t →
      3 ^ a * 5 ^ b * c ∣ 2025 ^ (Nat.totient c * t) - 15 ^ (Nat.totient c * t) := by
    intro t h1 h2
    rw [factor_eq]
    exact mul_dvd_mul (pow_dvd_fifteen_pow a b _ h1 h2) (coprime_dvd_135 c t hc)
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h
      simp at hc
    · exact h
  have hφ : 1 ≤ Nat.totient c := Nat.totient_pos.2 hc0
  have h5 : ∀ n : ℕ, n < 5 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  have h3 : ∀ n : ℕ, n < 3 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp at hn
    refine ⟨Nat.totient c * 1, ?_, ?_, hdiv 1 (by simp) (by simp)⟩
    · omega
    · have := Nat.totient_lt c (by omega)
      simpa using this
  · have hMpos : 0 < max a b := by omega
    have hM : max a b < 3 ^ a * 5 ^ b := by
      have h1 : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by norm_num)
      have h2 : 1 ≤ 5 ^ b := Nat.one_le_pow b 5 (by norm_num)
      rcases le_total a b with hab | hab
      · rw [max_eq_right hab]
        have := h5 b
        nlinarith
      · rw [max_eq_left hab]
        have := h3 a
        nlinarith
    have hle : max a b ≤ Nat.totient c * max a b := Nat.le_mul_of_pos_left _ hφ
    refine ⟨Nat.totient c * max a b, Nat.mul_pos hφ hMpos, ?_,
      hdiv _ (le_trans (le_max_left a b) hle) (le_trans (le_max_right a b) hle)⟩
    have hφc : Nat.totient c ≤ c := Nat.totient_le c
    calc Nat.totient c * max a b ≤ c * max a b := Nat.mul_le_mul_right _ hφc
      _ < 3 ^ a * 5 ^ b * c := by nlinarith

theorem putnam_2025_b3 :
    putnam_2025_b3_solution ↔
    ∀ S : Set ℕ,
      S.Nonempty →
      (∀ n ∈ S, 0 < n) →
      (∀ n ∈ S, ∀ d : ℕ, 0 < d → d ∣ (2025 ^ n - 15 ^ n) → d ∈ S) →
      S = {n : ℕ | 0 < n} := by
  constructor
  · intro _ S hne hpos hcl
    obtain ⟨m, hm⟩ := hne
    refine Set.ext fun n => ⟨fun h => hpos n h, fun hn => ?_⟩
    revert hn
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      change 0 < n at hn
      rcases Nat.lt_or_ge n 2 with h | h
      · have h1 : n = 1 := by omega
        subst h1
        exact hcl m hm 1 one_pos (one_dvd _)
      · obtain ⟨a, b, c, hc, rfl⟩ := decomp n hn
        obtain ⟨k, hk0, hkn, hdvd⟩ := key a b c hc h
        exact hcl k (ih k hkn hk0) _ (lt_of_lt_of_le (by norm_num) h) hdvd
  · intro _
    trivial

#print axioms putnam_2025_b3
