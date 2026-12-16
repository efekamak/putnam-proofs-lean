import Mathlib

open Nat

-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2023_a1_solution : ℕ := 18
/--
For a positive integer $n$, let $f_n(x) = \cos(x) \cos(2x) \cos(3x) \cdots \cos(nx)$. Find the smallest $n$ such that $|f_n''(0)| > 2023$.
-/
lemma second_deriv_prod_cos (n : ℕ) :
    iteratedDeriv 2 (fun x : ℝ => ∏ i ∈ Finset.Icc 1 n, Real.cos (i * x)) 0
      = -(∑ i ∈ Finset.Icc 1 n, ((i : ℝ)) ^ 2) := by
  have h2 : ∀ f : ℝ → ℝ, iteratedDeriv 2 f = deriv (deriv f) := by
    intro f
    show iteratedDeriv (1+1) f = _
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have step : ∀ (f : ℝ → ℝ) (c : ℝ), Differentiable ℝ f → Differentiable ℝ (deriv f) →
      f 0 = 1 → deriv f 0 = 0 →
      Differentiable ℝ (fun x => f x * Real.cos (c * x)) ∧
      Differentiable ℝ (deriv (fun x => f x * Real.cos (c * x))) ∧
      deriv (fun x => f x * Real.cos (c * x)) 0 = 0 ∧
      deriv (deriv (fun x => f x * Real.cos (c * x))) 0 = deriv (deriv f) 0 - c ^ 2 := by
    intro f c h1 h2' h3 h4
    have hg : ∀ x, HasDerivAt (fun x => Real.cos (c * x)) (-Real.sin (c * x) * c) x := by
      intro x
      exact (((hasDerivAt_id' x).const_mul c).cos).congr_deriv (by simp)
    have hgd : ∀ x, HasDerivAt (fun x => -Real.sin (c * x) * c)
        (-(Real.cos (c * x) * c) * c) x := by
      intro x
      exact ((((hasDerivAt_id' x).const_mul c).sin).neg.mul_const c).congr_deriv (by simp)
    have hF : ∀ x, HasDerivAt (fun x => f x * Real.cos (c * x))
        (deriv f x * Real.cos (c * x) + f x * (-Real.sin (c * x) * c)) x :=
      fun x => ((h1 x).hasDerivAt.mul (hg x))
    have hFd : deriv (fun x => f x * Real.cos (c * x))
        = fun x => deriv f x * Real.cos (c * x) + f x * (-Real.sin (c * x) * c) :=
      funext fun x => (hF x).deriv
    have hG : ∀ x, HasDerivAt
        (fun x => deriv f x * Real.cos (c * x) + f x * (-Real.sin (c * x) * c))
        (deriv (deriv f) x * Real.cos (c * x) + deriv f x * (-Real.sin (c * x) * c)
          + (deriv f x * (-Real.sin (c * x) * c)
            + f x * (-(Real.cos (c * x) * c) * c))) x :=
      fun x => (((h2' x).hasDerivAt.mul (hg x)).add ((h1 x).hasDerivAt.mul (hgd x)))
    refine ⟨fun x => (hF x).differentiableAt, ?_, ?_, ?_⟩
    · rw [hFd]; exact fun x => (hG x).differentiableAt
    · rw [hFd]
      simp only [mul_zero, Real.sin_zero, Real.cos_zero, h3, h4]
      ring
    · rw [hFd, (hG 0).deriv]
      simp only [mul_zero, Real.sin_zero, Real.cos_zero, h3, h4]
      ring
  have key : ∀ n : ℕ,
      Differentiable ℝ (fun x : ℝ => ∏ i ∈ Finset.Icc 1 n, Real.cos (i * x)) ∧
      Differentiable ℝ (deriv (fun x : ℝ => ∏ i ∈ Finset.Icc 1 n, Real.cos (i * x))) ∧
      deriv (fun x : ℝ => ∏ i ∈ Finset.Icc 1 n, Real.cos (i * x)) 0 = 0 ∧
      deriv (deriv (fun x : ℝ => ∏ i ∈ Finset.Icc 1 n, Real.cos (i * x))) 0
        = -(∑ i ∈ Finset.Icc 1 n, ((i : ℝ)) ^ 2) := by
    intro n
    induction n with
    | zero =>
      have e : Finset.Icc 1 0 = (∅ : Finset ℕ) := by simp
      simp [e]
    | succ k ih =>
      obtain ⟨hf1, hf2, hf3, hf4⟩ := ih
      have hprod : (fun x : ℝ => ∏ i ∈ Finset.Icc 1 (k+1), Real.cos (i * x))
          = fun x => (∏ i ∈ Finset.Icc 1 k, Real.cos (i * x)) * Real.cos (((k:ℝ)+1) * x) := by
        funext x
        rw [Finset.prod_Icc_succ_top (by omega), Nat.cast_add, Nat.cast_one]
      rw [hprod]
      have h0 : (fun x : ℝ => ∏ i ∈ Finset.Icc 1 k, Real.cos (i * x)) 0 = 1 := by simp
      obtain ⟨s1, s2, s3, s4⟩ := step _ ((k:ℝ)+1) hf1 hf2 h0 hf3
      refine ⟨s1, s2, s3, ?_⟩
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast
      linarith [s4, hf4]
  rw [h2]
  exact (key n).2.2.2

lemma sum_sq_cast (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, ((i : ℝ)) ^ 2) = ((∑ i ∈ Finset.Icc 1 n, i ^ 2 : ℕ) : ℝ) := by
  push_cast
  rfl

lemma sum_sq_le_of_le_17 (n : ℕ) (hn : n ≤ 17) :
    ∑ i ∈ Finset.Icc 1 n, i ^ 2 ≤ 2023 := by
  interval_cases n <;> first | decide +kernel | decide | simp [Finset.sum_Icc_succ_top]

lemma sum_sq_18 : ∑ i ∈ Finset.Icc 1 18, i ^ 2 = 2109 := by decide

theorem putnam_2023_a1
  (f : ℕ → ℝ → ℝ)
  (hf : ∀ n > 0, f n = fun x : ℝ => ∏ i ∈ Finset.Icc 1 n, Real.cos (i * x)) :
  IsLeast {n | 0 < n ∧ |iteratedDeriv 2 (f n) 0| > 2023} putnam_2023_a1_solution := by
  have key : ∀ n > 0, |iteratedDeriv 2 (f n) 0|
      = ((∑ i ∈ Finset.Icc 1 n, i ^ 2 : ℕ) : ℝ) := by
    intro n hn
    rw [hf n hn, second_deriv_prod_cos n, abs_neg,
      abs_of_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _)), sum_sq_cast]
  constructor
  · show 0 < 18 ∧ |iteratedDeriv 2 (f 18) 0| > 2023
    refine ⟨by norm_num, ?_⟩
    rw [key 18 (by norm_num), sum_sq_18]
    norm_num
  · intro n hn
    obtain ⟨hn0, hgt⟩ := hn
    show 18 ≤ n
    by_contra h
    push_neg at h
    have hle := sum_sq_le_of_le_17 n (by omega)
    have hle' : ((∑ i ∈ Finset.Icc 1 n, i ^ 2 : ℕ) : ℝ) ≤ 2023 := by
      exact_mod_cast hle
    rw [key n hn0] at hgt
    linarith

#print axioms putnam_2023_a1
