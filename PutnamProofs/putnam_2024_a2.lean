import Mathlib

open Polynomial

-- The answer below is PutnamBench's reference answer, given to the prover.
noncomputable abbrev putnam_2024_a2_solution : Set â„[X] := {s â€¢ X + C a | (s : â„¤Ë£) (a : â„)}
/--
For which real polynomials $p$ is there a real polynomial $q$ such that
$p(p(x)) - x = (p(x) - x)^2q(x)$ for all real $x$?
-/
lemma taylor_dvd (p f g : â„[X]) :
    (f - g) ^ 2 âˆ£ p.comp f - p.comp g - (f - g) * (derivative p).comp g := by
  have key : âˆ€ n : â„•, (f-g)^2 âˆ£ f^n - g^n - (f-g)*((n:â„[X]) * g^(n-1)) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel] at ih âŠ¢
        have e : f^(m+1+1) - g^(m+1+1) - (f-g)*(((m+1+1 : â„•) : â„[X]) * g^(m+1))
            = f * (f^(m+1) - g^(m+1) - (f-g)*(((m+1 : â„•) : â„[X]) * g^m))
              + (f-g)^2 * (((m+1 : â„•) : â„[X]) * g^m) := by
          push_cast
          ring
        rw [e]
        exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : (p+q).comp f - (p+q).comp g - (f-g) * (derivative (p+q)).comp g
        = (p.comp f - p.comp g - (f - g) * (derivative p).comp g)
          + (q.comp f - q.comp g - (f - g) * (derivative q).comp g) := by
      simp only [add_comp, derivative_add]
      ring
    rw [e]
    exact dvd_add hp hq
  | monomial n a =>
    have e : (monomial n a).comp f - (monomial n a).comp g
          - (f - g) * (derivative (monomial n a)).comp g
        = C a * (f^n - g^n - (f-g)*((n:â„[X]) * g^(n-1))) := by
      simp only [monomial_comp, derivative_monomial, map_mul, map_natCast]
      ring
    rw [e]
    exact dvd_mul_of_dvd_right (key n) _

lemma dvd_deriv_add_one (p q : â„[X]) (h : p.comp p - X = (p - X) ^ 2 * q)
    (hp : p â‰  X) : (p - X) âˆ£ derivative p + 1 := by
  have h1 := taylor_dvd p p X
  rw [comp_X, comp_X] at h1
  have h2 : p.comp p - p - (p - X) * derivative p
      = (p - X) ^ 2 * q - (p - X) * (derivative p + 1) := by
    rw [â† h]; ring
  rw [h2] at h1
  have h3 : (p - X) ^ 2 âˆ£ (p - X) * (derivative p + 1) :=
    (dvd_sub_right (dvd_mul_right _ _)).mp h1
  rw [sq] at h3
  exact (mul_dvd_mul_iff_left (sub_ne_zero.mpr hp)).mp h3

lemma natDegree_le_one_of_dvd (p : â„[X]) (h : (p - X) âˆ£ derivative p + 1) :
    p.natDegree â‰¤ 1 := by
  by_contra hc
  push_neg at hc
  have h1 : (p - X).natDegree = p.natDegree := by
    apply natDegree_sub_eq_left_of_natDegree_lt
    rw [natDegree_X]; omega
  have h2 : (derivative p + 1).natDegree < (p - X).natDegree := by
    have ha := natDegree_derivative_le p
    have hb := natDegree_add_le (derivative p) 1
    rw [natDegree_one] at hb
    omega
  have h3 : derivative p + 1 = 0 := eq_zero_of_dvd_of_natDegree_lt h h2
  have h4 : derivative p = -1 := eq_neg_of_add_eq_zero_left h3
  have h5 : (derivative p).natDegree = 0 := by rw [h4, natDegree_neg, natDegree_one]
  have h6 : (derivative p).coeff (p.natDegree - 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  rw [coeff_derivative] at h6
  have e : p.natDegree - 1 + 1 = p.natDegree := by omega
  rw [e, coeff_natDegree] at h6
  have hp0 : p â‰  0 := by
    intro h0
    simp [h0] at hc
  have hl := leadingCoeff_ne_zero.mpr hp0
  rcases mul_eq_zero.mp h6 with h7 | h7
  Â· exact hl h7
  Â· have : (0:â„) < ((p.natDegree - 1 : â„•) : â„) + 1 := by positivity
    linarith

lemma linear_case (a b : â„) (q : â„[X])
    (h : âˆ€ x : â„, a * (a * x + b) + b - x = (a * x + b - x) ^ 2 * q.eval x) :
    a = 1 âˆ¨ a = -1 := by
  by_cases ha : a = 1
  Â· left; exact ha
  Â· right
    have ha' : a - 1 â‰  0 := sub_ne_zero.mpr ha
    set L : â„[X] := C (a-1) * X + C b with hL
    have hLdeg : L.natDegree = 1 := natDegree_linear ha'
    have hL0 : L â‰  0 := by
      intro h0
      rw [h0] at hLdeg
      simp at hLdeg
    have key : L * C (a+1) = L * (L * q) := by
      apply Polynomial.funext
      intro x
      simp only [hL, eval_mul, eval_add, eval_C, eval_X]
      linear_combination h x
    have k2 := mul_left_cancelâ‚€ hL0 key
    by_cases hq : q = 0
    Â· rw [hq, mul_zero] at k2
      have : a + 1 = 0 := C_eq_zero.mp k2
      linarith
    Â· exfalso
      have := congrArg natDegree k2
      rw [natDegree_C, natDegree_mul hL0 hq, hLdeg] at this
      omega

lemma mem_solution (s : â„¤Ë£) (a : â„) : âˆƒ q : â„[X], âˆ€ x,
    (s â€¢ X + C a).eval ((s â€¢ X + C a).eval x) - x
      = ((s â€¢ X + C a).eval x - x) ^ 2 * q.eval x := by
  rcases Int.units_eq_one_or s with rfl | rfl
  Â· have h : âˆ€ y : â„, ((1 : â„¤Ë£) â€¢ X + C a : â„[X]).eval y = y + a := by
      intro y; simp
    rcases eq_or_ne a 0 with ha | ha
    Â· refine âŸ¨0, fun x => ?_âŸ©
      rw [h, h, eval_zero, ha]
      ring
    Â· refine âŸ¨C (2 / a), fun x => ?_âŸ©
      rw [h, h, eval_C, show x + a - x = a by ring, sq, mul_assoc,
        mul_div_cancelâ‚€ _ ha]
      ring
  Â· have h : âˆ€ y : â„, ((-1 : â„¤Ë£) â€¢ X + C a : â„[X]).eval y = -y + a := by
      intro y; simp [Units.smul_def]
    refine âŸ¨0, fun x => ?_âŸ©
    rw [h, h, eval_zero]
    ring

theorem putnam_2024_a2 :
    { p : Polynomial â„ | âˆƒ (q : Polynomial â„),
      âˆ€ x, p.eval (p.eval x) - x = (p.eval x - x) ^ 2 * q.eval x } = putnam_2024_a2_solution := by
  ext p
  constructor
  Â· rintro âŸ¨q, hqâŸ©
    have hpoly : p.comp p - X = (p - X) ^ 2 * q :=
      Polynomial.funext (fun x => by simpa [eval_comp] using hq x)
    by_cases hX : p = X
    Â· exact âŸ¨1, 0, by simp [hX]âŸ©
    Â· have hdeg := natDegree_le_one_of_dvd p (dvd_deriv_add_one p q hpoly hX)
      obtain âŸ¨a, b, hpâŸ© : âˆƒ a b, p = C a * X + C b :=
        âŸ¨_, _, eq_X_add_C_of_natDegree_le_one hdegâŸ©
      subst hp
      have hlin := linear_case a b q (fun x => by simpa using hq x)
      rcases hlin with ha | ha
      Â· refine âŸ¨1, b, ?_âŸ©
        rw [ha]; simp
      Â· refine âŸ¨-1, b, ?_âŸ©
        rw [ha]; simp
  Â· rintro âŸ¨s, a, rflâŸ©
    exact mem_solution s a

#print axioms putnam_2024_a2
