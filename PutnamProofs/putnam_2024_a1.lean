import Mathlib

-- The answer below is PutnamBench's reference answer, given to the prover.
noncomputable abbrev putnam_2024_a1_solution : Set ℕ := {1}
/--
Determine all positive integers $n$ for which there exist positive integers $a$, $b$ and $c$ satisfying $2a^n + 3b^n = 4c^n$.
-/
lemma even_of_sol_ge3 (n a b c : ℕ) (hn : 3 ≤ n) (h : 2*a^n + 3*b^n = 4*c^n) :
    2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hb : 2 ∣ b := by
    have h1 : 2 ∣ b^(m+3) := by omega
    exact Nat.prime_two.dvd_of_dvd_pow h1
  obtain ⟨b', rfl⟩ := hb
  obtain ⟨K, hK⟩ : ∃ K, (2*b')^(m+3) = 8*K := ⟨2^m*b'^(m+3), by ring⟩
  rw [hK] at h
  have ha : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ a^(m+3) by omega)
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨L, hL⟩ : ∃ L, (2*a')^(m+3) = 8*L := ⟨2^m*a'^(m+3), by ring⟩
  rw [hL] at h
  have hc : 2 ∣ c := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ c^(m+3) by omega)
  exact ⟨dvd_mul_right 2 a', dvd_mul_right 2 b', hc⟩

lemma three_dvd_of_sol_two (a b c : ℕ) (h : 2*a^2 + 3*b^2 = 4*c^2) :
    3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c := by
  have key : ∀ x y z : ZMod 9, 2*x^2+3*y^2=4*z^2 →
      (x.val % 3 = 0 ∧ y.val % 3 = 0 ∧ z.val % 3 = 0) := by
    decide +kernel
  have h' := congrArg (Nat.cast : ℕ → ZMod 9) h
  push_cast at h'
  obtain ⟨h1, h2, h3⟩ := key _ _ _ h'
  rw [ZMod.val_natCast] at h1 h2 h3
  refine ⟨by omega, by omega, by omega⟩

lemma no_sol_descent (n p : ℕ) (hp : 2 ≤ p)
    (hd : ∀ a b c : ℕ, 2*a^n + 3*b^n = 4*c^n → p ∣ a ∧ p ∣ b ∧ p ∣ c) :
    ∀ a b c : ℕ, 0 < a → 2*a^n + 3*b^n = 4*c^n → False := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b c ha h
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩ := hd a b c h
    subst ha' hb' hc'
    have hpn : 0 < p ^ n := pow_pos (by omega) n
    have h2 : p^n * (2*a'^n+3*b'^n) = p^n*(4*c'^n) := by
      simp only [mul_pow] at h
      linarith
    have h3 : 2*a'^n+3*b'^n = 4*c'^n := Nat.eq_of_mul_eq_mul_left hpn h2
    have hapos : 0 < a' := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
    have hlt : a' < p * a' := by nlinarith
    exact ih a' hlt b' c' hapos h3

theorem putnam_2024_a1 :
    {n : ℕ | 0 < n ∧ ∃ (a b c : ℕ), 0 < a ∧ 0 < b ∧ 0 < c ∧ 2*a^n + 3*b^n = 4*c^n}
      = putnam_2024_a1_solution := by
  ext n
  simp only [Set.mem_setOf_eq, putnam_2024_a1_solution, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, a, b, c, ha, hb, hc, h⟩
    by_contra hne
    rcases (show n = 2 ∨ 3 ≤ n by omega) with h2 | h3
    · subst h2
      exact no_sol_descent 2 3 (by norm_num)
        (fun a b c h => three_dvd_of_sol_two a b c h) a b c ha h
    · exact no_sol_descent n 2 le_rfl
        (fun a b c h => even_of_sol_ge3 n a b c h3 h) a b c ha h
  · rintro rfl
    exact ⟨by norm_num, 1, 2, 2, by norm_num⟩

#print axioms putnam_2024_a1
