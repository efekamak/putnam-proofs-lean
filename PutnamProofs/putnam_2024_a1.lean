import Mathlib

-- The answer below is PutnamBench's reference answer, given to the prover.
noncomputable abbrev putnam_2024_a1_solution : Set â„• := {1}
/--
Determine all positive integers $n$ for which there exist positive integers $a$, $b$ and $c$ satisfying $2a^n + 3b^n = 4c^n$.
-/
lemma even_of_sol_ge3 (n a b c : â„•) (hn : 3 â‰¤ n) (h : 2*a^n + 3*b^n = 4*c^n) :
    2 âˆ£ a âˆ§ 2 âˆ£ b âˆ§ 2 âˆ£ c := by
  obtain âŸ¨m, rflâŸ© : âˆƒ m, n = m + 3 := âŸ¨n - 3, by omegaâŸ©
  have hb : 2 âˆ£ b := by
    have h1 : 2 âˆ£ b^(m+3) := by omega
    exact Nat.prime_two.dvd_of_dvd_pow h1
  obtain âŸ¨b', rflâŸ© := hb
  obtain âŸ¨K, hKâŸ© : âˆƒ K, (2*b')^(m+3) = 8*K := âŸ¨2^m*b'^(m+3), by ringâŸ©
  rw [hK] at h
  have ha : 2 âˆ£ a := Nat.prime_two.dvd_of_dvd_pow (show 2 âˆ£ a^(m+3) by omega)
  obtain âŸ¨a', rflâŸ© := ha
  obtain âŸ¨L, hLâŸ© : âˆƒ L, (2*a')^(m+3) = 8*L := âŸ¨2^m*a'^(m+3), by ringâŸ©
  rw [hL] at h
  have hc : 2 âˆ£ c := Nat.prime_two.dvd_of_dvd_pow (show 2 âˆ£ c^(m+3) by omega)
  exact âŸ¨dvd_mul_right 2 a', dvd_mul_right 2 b', hcâŸ©

lemma three_dvd_of_sol_two (a b c : â„•) (h : 2*a^2 + 3*b^2 = 4*c^2) :
    3 âˆ£ a âˆ§ 3 âˆ£ b âˆ§ 3 âˆ£ c := by
  have key : âˆ€ x y z : ZMod 9, 2*x^2+3*y^2=4*z^2 â†’
      (x.val % 3 = 0 âˆ§ y.val % 3 = 0 âˆ§ z.val % 3 = 0) := by
    decide +kernel
  have h' := congrArg (Nat.cast : â„• â†’ ZMod 9) h
  push_cast at h'
  obtain âŸ¨h1, h2, h3âŸ© := key _ _ _ h'
  rw [ZMod.val_natCast] at h1 h2 h3
  refine âŸ¨by omega, by omega, by omegaâŸ©

lemma no_sol_descent (n p : â„•) (hp : 2 â‰¤ p)
    (hd : âˆ€ a b c : â„•, 2*a^n + 3*b^n = 4*c^n â†’ p âˆ£ a âˆ§ p âˆ£ b âˆ§ p âˆ£ c) :
    âˆ€ a b c : â„•, 0 < a â†’ 2*a^n + 3*b^n = 4*c^n â†’ False := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b c ha h
    obtain âŸ¨âŸ¨a', ha'âŸ©, âŸ¨b', hb'âŸ©, âŸ¨c', hc'âŸ©âŸ© := hd a b c h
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
    {n : â„• | 0 < n âˆ§ âˆƒ (a b c : â„•), 0 < a âˆ§ 0 < b âˆ§ 0 < c âˆ§ 2*a^n + 3*b^n = 4*c^n}
      = putnam_2024_a1_solution := by
  ext n
  simp only [Set.mem_setOf_eq, putnam_2024_a1_solution, Set.mem_singleton_iff]
  constructor
  Â· rintro âŸ¨hn, a, b, c, ha, hb, hc, hâŸ©
    by_contra hne
    rcases (show n = 2 âˆ¨ 3 â‰¤ n by omega) with h2 | h3
    Â· subst h2
      exact no_sol_descent 2 3 (by norm_num)
        (fun a b c h => three_dvd_of_sol_two a b c h) a b c ha h
    Â· exact no_sol_descent n 2 le_rfl
        (fun a b c h => even_of_sol_ge3 n a b c h3 h) a b c ha h
  Â· rintro rfl
    exact âŸ¨by norm_num, 1, 2, 2, by norm_numâŸ©

#print axioms putnam_2024_a1
