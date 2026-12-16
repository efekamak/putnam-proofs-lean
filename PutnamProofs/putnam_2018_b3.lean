import Mathlib

-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2018_b3_solution : Set ℕ := {2^2, 2^4, 2^16, 2^256}
/--
Find all positive integers $n < 10^{100}$ for which simultaneously $n$ divides $2^n$, $n-1$ divides $2^n-1$, and $n-2$ divides $2^n - 2$.
-/
lemma pow2_of_dvd (n : ℕ) (hn : 0 < n) (h : n ∣ 2 ^ n) : ∃ k : ℕ, n = 2 ^ k := by
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
  exact ⟨k, hk⟩

lemma int_two_pow_sub_one_dvd (a b : ℕ) (ha : 0 < a) :
    ((2 : ℤ) ^ a - 1 ∣ (2 : ℤ) ^ b - 1) ↔ a ∣ b := by
  have key : ∀ k : ℕ, (2:ℤ)^a - 1 ∣ ((2:ℤ)^a)^k - 1 := by
    intro k
    have := sub_dvd_pow_sub_pow ((2:ℤ)^a) 1 k
    rwa [one_pow] at this
  constructor
  · intro h
    have h2 : (2:ℤ)^b - 1 = 2^(b%a) * (((2:ℤ)^a)^(b/a) - 1) + (2^(b%a) - 1) := by
      have : (2:ℤ)^b = 2^(b%a) * ((2:ℤ)^a)^(b/a) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      rw [this]; ring
    rw [h2] at h
    have h3 := (dvd_add_right ((key (b/a)).mul_left _)).mp h
    apply Nat.dvd_of_mod_eq_zero
    by_contra hne
    have hlt : b % a < a := Nat.mod_lt _ ha
    have p1 : (1:ℤ) < 2^(b%a) := one_lt_pow₀ (by norm_num) hne
    have p2 : (2:ℤ)^(b%a) < 2^a := pow_lt_pow_right₀ (by norm_num) hlt
    have := Int.le_of_dvd (by linarith) h3
    linarith
  · rintro ⟨k, rfl⟩
    rw [pow_mul]
    exact key k

lemma conds_iff (k : ℕ) (hk : 2 ≤ k) :
    ((2 : ℤ) ^ k ∣ (2 : ℤ) ^ (2 ^ k) ∧ (2 : ℤ) ^ k - 1 ∣ (2 : ℤ) ^ (2 ^ k) - 1 ∧
      (2 : ℤ) ^ k - 2 ∣ (2 : ℤ) ^ (2 ^ k) - 2) ↔
    (k ∣ 2 ^ k ∧ (k - 1) ∣ 2 ^ k - 1) := by
  have h1 : (2 : ℤ) ^ k ∣ (2 : ℤ) ^ (2 ^ k) :=
    pow_dvd_pow 2 (Nat.le_of_lt Nat.lt_two_pow_self)
  have h2 := int_two_pow_sub_one_dvd k (2 ^ k) (by omega)
  have h3 : ((2 : ℤ) ^ k - 2 ∣ (2 : ℤ) ^ (2 ^ k) - 2) ↔ (k - 1) ∣ 2 ^ k - 1 := by
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have e1 : (2 : ℤ) ^ k - 2 = 2 * (2 ^ (k - 1) - 1) := by
      have : (2 : ℤ) ^ k = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [this]; ring
    have e2 : (2 : ℤ) ^ (2 ^ k) - 2 = 2 * (2 ^ (2 ^ k - 1) - 1) := by
      have : (2 : ℤ) ^ (2 ^ k) = 2 * 2 ^ (2 ^ k - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [this]; ring
    rw [e1, e2, mul_dvd_mul_iff_left (two_ne_zero)]
    exact int_two_pow_sub_one_dvd (k - 1) (2 ^ k - 1) (by omega)
  constructor
  · rintro ⟨_, a, b⟩
    exact ⟨h2.1 a, h3.1 b⟩
  · rintro ⟨a, b⟩
    exact ⟨h1, h2.2 a, h3.2 b⟩

lemma k_char (k : ℕ) (hk : 2 ≤ k) :
    (k ∣ 2 ^ k ∧ (k - 1) ∣ 2 ^ k - 1) ↔ ∃ j : ℕ, k = 2 ^ (2 ^ j) := by
  have h : ∀ n : ℕ, ((2^n - 1 : ℕ) : ℤ) = (2:ℤ)^n - 1 := by
    intro n
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  have key : ∀ a b : ℕ, 0 < a → ((2^a - 1 : ℕ) ∣ 2^b - 1 ↔ a ∣ b) := by
    intro a b ha
    rw [← int_two_pow_sub_one_dvd a b ha, ← h, ← h, Int.natCast_dvd_natCast]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨m, rfl⟩ := pow2_of_dvd k (by omega) h1
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp at hk
      · exact h0
    have := (key m (2^m) hm).1 h2
    obtain ⟨j, rfl⟩ := pow2_of_dvd m hm this
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    constructor
    · exact pow_dvd_pow 2 (Nat.lt_two_pow_self).le
    · exact (key _ _ (by positivity)).2 (pow_dvd_pow 2 (Nat.lt_two_pow_self).le)

lemma bound (j : ℕ) : 2 ^ (2 ^ (2 ^ j)) < 10 ^ 100 ↔ j ≤ 3 := by
  constructor
  · intro h
    by_contra hj
    have hj' : 4 ≤ j := by omega
    have h1 : 2 ^ 4 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj'
    have h2 : 2 ^ (2 ^ 4) ≤ 2 ^ (2 ^ j) := Nat.pow_le_pow_right (by norm_num) h1
    have h0 : 512 ≤ 2 ^ (2 ^ 4) := by norm_num
    have h3 : 512 ≤ 2 ^ (2 ^ j) := le_trans h0 h2
    have h4 : 2 ^ 512 ≤ 2 ^ (2 ^ (2 ^ j)) := Nat.pow_le_pow_right (by norm_num) h3
    have h5 : (10 : ℕ) ^ 100 ≤ 2 ^ 512 := by
      have a : (10 : ℕ) ^ 100 ≤ (2 ^ 4) ^ 100 := Nat.pow_le_pow_left (by norm_num) 100
      rw [← pow_mul] at a
      exact le_trans a (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    exact absurd h (not_lt.mpr (le_trans h5 h4))
  · intro hj
    have h1 : 2 ^ j ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hj
    have h2 : 2 ^ (2 ^ j) ≤ 2 ^ (2 ^ 3) := Nat.pow_le_pow_right (by norm_num) h1
    have h0 : 2 ^ (2 ^ 3) = 256 := by norm_num
    have h3 : 2 ^ (2 ^ j) ≤ 256 := h0 ▸ h2
    have h4 : 2 ^ (2 ^ (2 ^ j)) ≤ 2 ^ 256 := Nat.pow_le_pow_right (by norm_num) h3
    have h5 : 2 ^ 256 < 10 ^ 100 := by norm_num
    exact lt_of_le_of_lt h4 h5

theorem putnam_2018_b3
  (n : ℕ) (hn : 0 < n) :
  (n < 10^100 ∧ ((n : ℤ) ∣ (2^n : ℤ) ∧ (n - 1 : ℤ) ∣ (2^n - 1 : ℤ) ∧ (n - 2 : ℤ) ∣ (2^n - 2 : ℤ))) ↔ n ∈ putnam_2018_b3_solution := by
  constructor
  · rintro ⟨hlt, h1, h2, h3⟩
    have h1' : n ∣ 2 ^ n := by exact_mod_cast h1
    obtain ⟨k, rfl⟩ := pow2_of_dvd n hn h1'
    push_cast at h1 h2 h3
    rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk
    · norm_num at h2
    · norm_num at h3
    · obtain ⟨j, rfl⟩ := (k_char k hk).1 ((conds_iff k hk).1 ⟨h1, h2, h3⟩)
      have hj : j ≤ 3 := (bound j).1 hlt
      interval_cases j <;>
        simp only [putnam_2018_b3_solution, Set.mem_insert_iff, Set.mem_singleton_iff] <;>
        norm_num
  · intro hmem
    have hex : ∃ j, j ≤ 3 ∧ n = 2 ^ (2 ^ (2 ^ j)) := by
      simp only [putnam_2018_b3_solution, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact ⟨0, by norm_num, by norm_num⟩
      · exact ⟨1, by norm_num, by norm_num⟩
      · exact ⟨2, by norm_num, by norm_num⟩
      · exact ⟨3, by norm_num, by norm_num⟩
    obtain ⟨j, hj, rfl⟩ := hex
    have hk : 2 ≤ 2 ^ (2 ^ j) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 ^ j) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    obtain ⟨h1, h2, h3⟩ := (conds_iff _ hk).2 ((k_char _ hk).2 ⟨j, rfl⟩)
    refine ⟨(bound j).2 hj, ?_, ?_, ?_⟩ <;> push_cast <;> assumption

#print axioms putnam_2018_b3
