import Mathlib

-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2018_b3_solution : Set â„• := {2^2, 2^4, 2^16, 2^256}
/--
Find all positive integers $n < 10^{100}$ for which simultaneously $n$ divides $2^n$, $n-1$ divides $2^n-1$, and $n-2$ divides $2^n - 2$.
-/
lemma pow2_of_dvd (n : â„•) (hn : 0 < n) (h : n âˆ£ 2 ^ n) : âˆƒ k : â„•, n = 2 ^ k := by
  obtain âŸ¨k, _, hkâŸ© := (Nat.dvd_prime_pow Nat.prime_two).1 h
  exact âŸ¨k, hkâŸ©

lemma int_two_pow_sub_one_dvd (a b : â„•) (ha : 0 < a) :
    ((2 : â„¤) ^ a - 1 âˆ£ (2 : â„¤) ^ b - 1) â†” a âˆ£ b := by
  have key : âˆ€ k : â„•, (2:â„¤)^a - 1 âˆ£ ((2:â„¤)^a)^k - 1 := by
    intro k
    have := sub_dvd_pow_sub_pow ((2:â„¤)^a) 1 k
    rwa [one_pow] at this
  constructor
  Â· intro h
    have h2 : (2:â„¤)^b - 1 = 2^(b%a) * (((2:â„¤)^a)^(b/a) - 1) + (2^(b%a) - 1) := by
      have : (2:â„¤)^b = 2^(b%a) * ((2:â„¤)^a)^(b/a) := by
        rw [â† pow_mul, â† pow_add, Nat.mod_add_div]
      rw [this]; ring
    rw [h2] at h
    have h3 := (dvd_add_right ((key (b/a)).mul_left _)).mp h
    apply Nat.dvd_of_mod_eq_zero
    by_contra hne
    have hlt : b % a < a := Nat.mod_lt _ ha
    have p1 : (1:â„¤) < 2^(b%a) := one_lt_powâ‚€ (by norm_num) hne
    have p2 : (2:â„¤)^(b%a) < 2^a := pow_lt_pow_rightâ‚€ (by norm_num) hlt
    have := Int.le_of_dvd (by linarith) h3
    linarith
  Â· rintro âŸ¨k, rflâŸ©
    rw [pow_mul]
    exact key k

lemma conds_iff (k : â„•) (hk : 2 â‰¤ k) :
    ((2 : â„¤) ^ k âˆ£ (2 : â„¤) ^ (2 ^ k) âˆ§ (2 : â„¤) ^ k - 1 âˆ£ (2 : â„¤) ^ (2 ^ k) - 1 âˆ§
      (2 : â„¤) ^ k - 2 âˆ£ (2 : â„¤) ^ (2 ^ k) - 2) â†”
    (k âˆ£ 2 ^ k âˆ§ (k - 1) âˆ£ 2 ^ k - 1) := by
  have h1 : (2 : â„¤) ^ k âˆ£ (2 : â„¤) ^ (2 ^ k) :=
    pow_dvd_pow 2 (Nat.le_of_lt Nat.lt_two_pow_self)
  have h2 := int_two_pow_sub_one_dvd k (2 ^ k) (by omega)
  have h3 : ((2 : â„¤) ^ k - 2 âˆ£ (2 : â„¤) ^ (2 ^ k) - 2) â†” (k - 1) âˆ£ 2 ^ k - 1 := by
    have hp : 1 â‰¤ 2 ^ k := Nat.one_le_two_pow
    have e1 : (2 : â„¤) ^ k - 2 = 2 * (2 ^ (k - 1) - 1) := by
      have : (2 : â„¤) ^ k = 2 * 2 ^ (k - 1) := by
        rw [â† pow_succ']
        congr 1
        omega
      rw [this]; ring
    have e2 : (2 : â„¤) ^ (2 ^ k) - 2 = 2 * (2 ^ (2 ^ k - 1) - 1) := by
      have : (2 : â„¤) ^ (2 ^ k) = 2 * 2 ^ (2 ^ k - 1) := by
        rw [â† pow_succ']
        congr 1
        omega
      rw [this]; ring
    rw [e1, e2, mul_dvd_mul_iff_left (two_ne_zero)]
    exact int_two_pow_sub_one_dvd (k - 1) (2 ^ k - 1) (by omega)
  constructor
  Â· rintro âŸ¨_, a, bâŸ©
    exact âŸ¨h2.1 a, h3.1 bâŸ©
  Â· rintro âŸ¨a, bâŸ©
    exact âŸ¨h1, h2.2 a, h3.2 bâŸ©

lemma k_char (k : â„•) (hk : 2 â‰¤ k) :
    (k âˆ£ 2 ^ k âˆ§ (k - 1) âˆ£ 2 ^ k - 1) â†” âˆƒ j : â„•, k = 2 ^ (2 ^ j) := by
  have h : âˆ€ n : â„•, ((2^n - 1 : â„•) : â„¤) = (2:â„¤)^n - 1 := by
    intro n
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  have key : âˆ€ a b : â„•, 0 < a â†’ ((2^a - 1 : â„•) âˆ£ 2^b - 1 â†” a âˆ£ b) := by
    intro a b ha
    rw [â† int_two_pow_sub_one_dvd a b ha, â† h, â† h, Int.natCast_dvd_natCast]
  constructor
  Â· rintro âŸ¨h1, h2âŸ©
    obtain âŸ¨m, rflâŸ© := pow2_of_dvd k (by omega) h1
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      Â· subst h0; simp at hk
      Â· exact h0
    have := (key m (2^m) hm).1 h2
    obtain âŸ¨j, rflâŸ© := pow2_of_dvd m hm this
    exact âŸ¨j, rflâŸ©
  Â· rintro âŸ¨j, rflâŸ©
    constructor
    Â· exact pow_dvd_pow 2 (Nat.lt_two_pow_self).le
    Â· exact (key _ _ (by positivity)).2 (pow_dvd_pow 2 (Nat.lt_two_pow_self).le)

lemma bound (j : â„•) : 2 ^ (2 ^ (2 ^ j)) < 10 ^ 100 â†” j â‰¤ 3 := by
  constructor
  Â· intro h
    by_contra hj
    have hj' : 4 â‰¤ j := by omega
    have h1 : 2 ^ 4 â‰¤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj'
    have h2 : 2 ^ (2 ^ 4) â‰¤ 2 ^ (2 ^ j) := Nat.pow_le_pow_right (by norm_num) h1
    have h0 : 512 â‰¤ 2 ^ (2 ^ 4) := by norm_num
    have h3 : 512 â‰¤ 2 ^ (2 ^ j) := le_trans h0 h2
    have h4 : 2 ^ 512 â‰¤ 2 ^ (2 ^ (2 ^ j)) := Nat.pow_le_pow_right (by norm_num) h3
    have h5 : (10 : â„•) ^ 100 â‰¤ 2 ^ 512 := by
      have a : (10 : â„•) ^ 100 â‰¤ (2 ^ 4) ^ 100 := Nat.pow_le_pow_left (by norm_num) 100
      rw [â† pow_mul] at a
      exact le_trans a (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    exact absurd h (not_lt.mpr (le_trans h5 h4))
  Â· intro hj
    have h1 : 2 ^ j â‰¤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hj
    have h2 : 2 ^ (2 ^ j) â‰¤ 2 ^ (2 ^ 3) := Nat.pow_le_pow_right (by norm_num) h1
    have h0 : 2 ^ (2 ^ 3) = 256 := by norm_num
    have h3 : 2 ^ (2 ^ j) â‰¤ 256 := h0 â–¸ h2
    have h4 : 2 ^ (2 ^ (2 ^ j)) â‰¤ 2 ^ 256 := Nat.pow_le_pow_right (by norm_num) h3
    have h5 : 2 ^ 256 < 10 ^ 100 := by norm_num
    exact lt_of_le_of_lt h4 h5

theorem putnam_2018_b3
  (n : â„•) (hn : 0 < n) :
  (n < 10^100 âˆ§ ((n : â„¤) âˆ£ (2^n : â„¤) âˆ§ (n - 1 : â„¤) âˆ£ (2^n - 1 : â„¤) âˆ§ (n - 2 : â„¤) âˆ£ (2^n - 2 : â„¤))) â†” n âˆˆ putnam_2018_b3_solution := by
  constructor
  Â· rintro âŸ¨hlt, h1, h2, h3âŸ©
    have h1' : n âˆ£ 2 ^ n := by exact_mod_cast h1
    obtain âŸ¨k, rflâŸ© := pow2_of_dvd n hn h1'
    push_cast at h1 h2 h3
    rcases (show k = 0 âˆ¨ k = 1 âˆ¨ 2 â‰¤ k by omega) with rfl | rfl | hk
    Â· norm_num at h2
    Â· norm_num at h3
    Â· obtain âŸ¨j, rflâŸ© := (k_char k hk).1 ((conds_iff k hk).1 âŸ¨h1, h2, h3âŸ©)
      have hj : j â‰¤ 3 := (bound j).1 hlt
      interval_cases j <;>
        simp only [putnam_2018_b3_solution, Set.mem_insert_iff, Set.mem_singleton_iff] <;>
        norm_num
  Â· intro hmem
    have hex : âˆƒ j, j â‰¤ 3 âˆ§ n = 2 ^ (2 ^ (2 ^ j)) := by
      simp only [putnam_2018_b3_solution, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      Â· exact âŸ¨0, by norm_num, by norm_numâŸ©
      Â· exact âŸ¨1, by norm_num, by norm_numâŸ©
      Â· exact âŸ¨2, by norm_num, by norm_numâŸ©
      Â· exact âŸ¨3, by norm_num, by norm_numâŸ©
    obtain âŸ¨j, hj, rflâŸ© := hex
    have hk : 2 â‰¤ 2 ^ (2 ^ j) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ â‰¤ 2 ^ (2 ^ j) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    obtain âŸ¨h1, h2, h3âŸ© := (conds_iff _ hk).2 ((k_char _ hk).2 âŸ¨j, rflâŸ©)
    refine âŸ¨(bound j).2 hj, ?_, ?_, ?_âŸ© <;> push_cast <;> assumption

#print axioms putnam_2018_b3
