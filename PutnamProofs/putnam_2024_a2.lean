import Mathlib

open Polynomial

-- The answer below is PutnamBench's reference answer, given to the prover.
noncomputable abbrev putnam_2024_a2_solution : Set ℝ[X] := {s • X + C a | (s : ℤˣ) (a : ℝ)}
/--
For which real polynomials $p$ is there a real polynomial $q$ such that
$p(p(x)) - x = (p(x) - x)^2q(x)$ for all real $x$?
-/
lemma taylor_dvd (p f g : ℝ[X]) :
    (f - g) ^ 2 ∣ p.comp f - p.comp g - (f - g) * (derivative p).comp g := by
  have key : ∀ n : ℕ, (f-g)^2 ∣ f^n - g^n - (f-g)*((n:ℝ[X]) * g^(n-1)) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel] at ih ⊢
        have e : f^(m+1+1) - g^(m+1+1) - (f-g)*(((m+1+1 : ℕ) : ℝ[X]) * g^(m+1))
            = f * (f^(m+1) - g^(m+1) - (f-g)*(((m+1 : ℕ) : ℝ[X]) * g^m))
              + (f-g)^2 * (((m+1 : ℕ) : ℝ[X]) * g^m) := by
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
        = C a * (f^n - g^n - (f-g)*((n:ℝ[X]) * g^(n-1))) := by
      simp only [monomial_comp, derivative_monomial, map_mul, map_natCast]
      ring
    rw [e]
    exact dvd_mul_of_dvd_right (key n) _

lemma dvd_deriv_add_one (p q : ℝ[X]) (h : p.comp p - X = (p - X) ^ 2 * q)
    (hp : p ≠ X) : (p - X) ∣ derivative p + 1 := by
  have h1 := taylor_dvd p p X
  rw [comp_X, comp_X] at h1
  have h2 : p.comp p - p - (p - X) * derivative p
      = (p - X) ^ 2 * q - (p - X) * (derivative p + 1) := by
    rw [← h]; ring
  rw [h2] at h1
  have h3 : (p - X) ^ 2 ∣ (p - X) * (derivative p + 1) :=
    (dvd_sub_right (dvd_mul_right _ _)).mp h1
  rw [sq] at h3
  exact (mul_dvd_mul_iff_left (sub_ne_zero.mpr hp)).mp h3

lemma natDegree_le_one_of_dvd (p : ℝ[X]) (h : (p - X) ∣ derivative p + 1) :
    p.natDegree ≤ 1 := by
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
  have hp0 : p ≠ 0 := by
    intro h0
    simp [h0] at hc
  have hl := leadingCoeff_ne_zero.mpr hp0
  rcases mul_eq_zero.mp h6 with h7 | h7
  · exact hl h7
  · have : (0:ℝ) < ((p.natDegree - 1 : ℕ) : ℝ) + 1 := by positivity
    linarith

lemma linear_case (a b : ℝ) (q : ℝ[X])
    (h : ∀ x : ℝ, a * (a * x + b) + b - x = (a * x + b - x) ^ 2 * q.eval x) :
    a = 1 ∨ a = -1 := by
  by_cases ha : a = 1
  · left; exact ha
  · right
    have ha' : a - 1 ≠ 0 := sub_ne_zero.mpr ha
    set L : ℝ[X] := C (a-1) * X + C b with hL
    have hLdeg : L.natDegree = 1 := natDegree_linear ha'
    have hL0 : L ≠ 0 := by
      intro h0
      rw [h0] at hLdeg
      simp at hLdeg
    have key : L * C (a+1) = L * (L * q) := by
      apply Polynomial.funext
      intro x
      simp only [hL, eval_mul, eval_add, eval_C, eval_X]
      linear_combination h x
    have k2 := mul_left_cancel₀ hL0 key
    by_cases hq : q = 0
    · rw [hq, mul_zero] at k2
      have : a + 1 = 0 := C_eq_zero.mp k2
      linarith
    · exfalso
      have := congrArg natDegree k2
      rw [natDegree_C, natDegree_mul hL0 hq, hLdeg] at this
      omega

lemma mem_solution (s : ℤˣ) (a : ℝ) : ∃ q : ℝ[X], ∀ x,
    (s • X + C a).eval ((s • X + C a).eval x) - x
      = ((s • X + C a).eval x - x) ^ 2 * q.eval x := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · have h : ∀ y : ℝ, ((1 : ℤˣ) • X + C a : ℝ[X]).eval y = y + a := by
      intro y; simp
    rcases eq_or_ne a 0 with ha | ha
    · refine ⟨0, fun x => ?_⟩
      rw [h, h, eval_zero, ha]
      ring
    · refine ⟨C (2 / a), fun x => ?_⟩
      rw [h, h, eval_C, show x + a - x = a by ring, sq, mul_assoc,
        mul_div_cancel₀ _ ha]
      ring
  · have h : ∀ y : ℝ, ((-1 : ℤˣ) • X + C a : ℝ[X]).eval y = -y + a := by
      intro y; simp [Units.smul_def]
    refine ⟨0, fun x => ?_⟩
    rw [h, h, eval_zero]
    ring

theorem putnam_2024_a2 :
    { p : Polynomial ℝ | ∃ (q : Polynomial ℝ),
      ∀ x, p.eval (p.eval x) - x = (p.eval x - x) ^ 2 * q.eval x } = putnam_2024_a2_solution := by
  ext p
  constructor
  · rintro ⟨q, hq⟩
    have hpoly : p.comp p - X = (p - X) ^ 2 * q :=
      Polynomial.funext (fun x => by simpa [eval_comp] using hq x)
    by_cases hX : p = X
    · exact ⟨1, 0, by simp [hX]⟩
    · have hdeg := natDegree_le_one_of_dvd p (dvd_deriv_add_one p q hpoly hX)
      obtain ⟨a, b, hp⟩ : ∃ a b, p = C a * X + C b :=
        ⟨_, _, eq_X_add_C_of_natDegree_le_one hdeg⟩
      subst hp
      have hlin := linear_case a b q (fun x => by simpa using hq x)
      rcases hlin with ha | ha
      · refine ⟨1, b, ?_⟩
        rw [ha]; simp
      · refine ⟨-1, b, ?_⟩
        rw [ha]; simp
  · rintro ⟨s, a, rfl⟩
    exact mem_solution s a

#print axioms putnam_2024_a2
