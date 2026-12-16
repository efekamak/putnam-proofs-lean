import Mathlib

open Polynomial

/--
Suppose that $P(x)=a_1x+a_2x^2+\cdots+a_nx^n$ is a polynomial with integer coefficients, with $a_1$ odd. Suppose that $e^{P(x)}=b_0+b_1x+b_2x^2+\dots$ for all $x$. Prove that $b_k$ is nonzero for all $k \geq 0$.
-/
lemma taylor_coeff_eq (b : ℕ → ℝ) (f : ℝ → ℝ)
    (h : ∀ x : ℝ, HasSum (fun i => b i * x ^ i) (f x)) (k : ℕ) :
    b k = iteratedDeriv k f 0 / (Nat.factorial k : ℝ) := by
  set p := FormalMultilinearSeries.ofScalars ℝ b with hp
  have hrad : ((2:NNReal) : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_tendsto (l := 0)
    have h2 := (h 2).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at h2
    refine h2.congr (fun n => ?_)
    simp [hp, FormalMultilinearSeries.ofScalars_norm, norm_mul]
  have hps : HasFPowerSeriesOnBall f p 0 ((2:NNReal) : ENNReal) :=
    { r_le := hrad
      r_pos := ENNReal.coe_pos.mpr (by norm_num)
      hasSum := by
        intro y _
        have h1 := h y
        have h2 : HasSum (fun n => y ^ n * b n) (f y) := by
          simpa [mul_comm] using h1
        simpa [hp, FormalMultilinearSeries.ofScalars_apply_eq] using h2 }
  have key := hps.factorial_smul 1 k
  have e := iteratedDeriv_eq_iteratedFDeriv (n := k) (f := f) (x := (0:ℝ)) (𝕜 := ℝ)
  rw [← e] at key
  simp [hp, FormalMultilinearSeries.ofScalars_apply_eq] at key
  have hk : (Nat.factorial k : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hk]
  linarith [key]

lemma iteratedDeriv_exp_zero (P : Polynomial ℤ) (hP : P.coeff 0 = 0) :
    iteratedDeriv 0 (fun x : ℝ => Real.exp (aeval x P)) 0 = 1 := by
  have h : aeval (0:ℝ) P = 0 := by
    first
    | (rw [← coeff_zero_eq_aeval_zero, hP]; simp)
    | (rw [aeval_def, eval₂_at_zero, hP]; simp)
  rw [iteratedDeriv_zero]
  simp [h]

lemma iteratedDeriv_exp_succ (P : Polynomial ℤ) (k : ℕ) :
    iteratedDeriv (k + 1) (fun x : ℝ => Real.exp (aeval x P)) 0 =
      ∑ j ∈ Finset.range (k + 1),
        ((((k.choose j : ℤ) * (Nat.factorial j : ℤ) * ((j : ℤ) + 1) * P.coeff (j + 1)) : ℤ) : ℝ) *
          iteratedDeriv (k - j) (fun x : ℝ => Real.exp (aeval x P)) 0 := by
  have hsum : ∀ (A A' : ℕ → ℝ → ℝ) (x : ℝ), (∀ i, HasDerivAt (A i) (A' i x) x) →
      ∀ m : ℕ, HasDerivAt (fun y => ∑ i ∈ Finset.range m, A i y)
        (∑ i ∈ Finset.range m, A' i x) x := by
    intro A A' x h m
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact hasDerivAt_const x (0:ℝ)
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (h m)
  have comb : ∀ (a b : ℕ → ℝ) (n : ℕ),
      ∑ i ∈ Finset.range (n+1), ((n.choose i : ℝ) * a (i+1) * b (n-i)
        + (n.choose i : ℝ) * a i * b (n-i+1))
      = ∑ i ∈ Finset.range (n+1+1), (((n+1).choose i : ℕ) : ℝ) * a i * b (n+1-i) := by
    intro a b n
    have hR : ∑ i ∈ Finset.range (n+1+1), (((n+1).choose i : ℕ) : ℝ) * a i * b (n+1-i)
        = ∑ i ∈ Finset.range (n+1), (((n+1).choose (i+1) : ℕ) : ℝ) * a (i+1) * b (n+1-(i+1))
          + (((n+1).choose 0 : ℕ) : ℝ) * a 0 * b (n+1-0) :=
      Finset.sum_range_succ' (fun i => (((n+1).choose i : ℕ) : ℝ) * a i * b (n+1-i)) (n+1)
    have hR2 : ∑ i ∈ Finset.range (n+1), (((n+1).choose (i+1) : ℕ) : ℝ) * a (i+1) * b (n+1-(i+1))
        = ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * a (i+1) * b (n-i)
          + ∑ i ∈ Finset.range (n+1), (n.choose (i+1) : ℝ) * a (i+1) * b (n-i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hc : (n+1).choose (i+1) = n.choose i + n.choose (i+1) := by
        first
        | exact Nat.choose_succ_succ n i
        | exact Nat.choose_succ_succ' n i
      rw [show n+1-(i+1) = n-i by omega, hc, Nat.cast_add]
      ring
    have hL2 : ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * a i * b (n-i+1)
        = ∑ i ∈ Finset.range n, (n.choose (i+1) : ℝ) * a (i+1) * b (n-(i+1)+1)
          + (n.choose 0 : ℝ) * a 0 * b (n-0+1) :=
      Finset.sum_range_succ' (fun i => (n.choose i : ℝ) * a i * b (n-i+1)) n
    have hL3 : ∑ i ∈ Finset.range n, (n.choose (i+1) : ℝ) * a (i+1) * b (n-(i+1)+1)
        = ∑ i ∈ Finset.range n, (n.choose (i+1) : ℝ) * a (i+1) * b (n-i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [show n-(i+1)+1 = n-i by omega]
    have hT : ∑ i ∈ Finset.range (n+1), (n.choose (i+1) : ℝ) * a (i+1) * b (n-i)
        = ∑ i ∈ Finset.range n, (n.choose (i+1) : ℝ) * a (i+1) * b (n-i) := by
      rw [Finset.sum_range_succ]; simp
    have h0 : (((n+1).choose 0 : ℕ) : ℝ) * a 0 * b (n+1-0)
        = (n.choose 0 : ℝ) * a 0 * b (n-0+1) := by simp
    rw [Finset.sum_add_distrib]
    linarith [hR, hR2, hL2, hL3, hT, h0]
  have leib : ∀ u v : ℝ → ℝ, (∀ n, Differentiable ℝ (iteratedDeriv n u)) →
      (∀ n, Differentiable ℝ (iteratedDeriv n v)) → ∀ (n : ℕ) (x : ℝ),
      iteratedDeriv n (fun y => u y * v y) x
        = ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * iteratedDeriv i u x
            * iteratedDeriv (n-i) v x := by
    intro u v hu hv n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      have hd : ∀ i y, HasDerivAt (iteratedDeriv i u) (iteratedDeriv (i+1) u y) y := by
        intro i y
        rw [iteratedDeriv_succ]
        exact (hu i y).hasDerivAt
      have hd' : ∀ i y, HasDerivAt (iteratedDeriv i v) (iteratedDeriv (i+1) v y) y := by
        intro i y
        rw [iteratedDeriv_succ]
        exact (hv i y).hasDerivAt
      have hfun : iteratedDeriv n (fun y => u y * v y)
          = fun y => ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * iteratedDeriv i u y
              * iteratedDeriv (n-i) v y := funext ih
      have key : HasDerivAt
          (fun y => ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * iteratedDeriv i u y
              * iteratedDeriv (n-i) v y)
          (∑ i ∈ Finset.range (n+1), ((n.choose i : ℝ) * iteratedDeriv (i+1) u x
              * iteratedDeriv (n-i) v x
              + (n.choose i : ℝ) * iteratedDeriv i u x * iteratedDeriv (n-i+1) v x)) x := by
        refine hsum (fun i y => (n.choose i : ℝ) * iteratedDeriv i u y
              * iteratedDeriv (n-i) v y)
            (fun i y => (n.choose i : ℝ) * iteratedDeriv (i+1) u y * iteratedDeriv (n-i) v y
              + (n.choose i : ℝ) * iteratedDeriv i u y * iteratedDeriv (n-i+1) v y)
            x (fun i => ?_) (n+1)
        exact ((hd i x).const_mul (n.choose i : ℝ)).mul (hd' (n-i) x)
      rw [iteratedDeriv_succ, hfun, key.deriv]
      exact comb (fun i => iteratedDeriv i u x) (fun j => iteratedDeriv j v x) n
  have hder : ∀ (q : ℤ[X]) (x : ℝ),
      HasDerivAt (fun x : ℝ => aeval x q) (aeval x (derivative q)) x := by
    intro q x
    first
    | exact Polynomial.hasDerivAt_aeval q x
    | exact Polynomial.hasDerivAt_aeval x q
    | exact Polynomial.hasDerivAt_aeval
    | (induction q using Polynomial.induction_on' with
        | add p q hp hq =>
          simp only [map_add]
          exact hp.add hq
        | monomial m a =>
          have h1 := (hasDerivAt_pow m x).const_mul (algebraMap ℤ ℝ a)
          simp only [aeval_monomial, derivative_monomial]
          convert h1 using 1
          simp <;> ring)
  have hu_iter : ∀ (q : ℤ[X]) (n : ℕ), iteratedDeriv n (fun x : ℝ => aeval x q)
      = fun x => aeval x ((⇑(derivative (R := ℤ)))^[n] q) := by
    intro q n
    induction n with
    | zero => exact iteratedDeriv_zero
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      rw [(hder _ x).deriv, Function.iterate_succ_apply']
  have hcoeff0 : ∀ q : ℤ[X], aeval (0:ℝ) q = ((q.coeff 0 : ℤ) : ℝ) := by
    intro q
    first
    | (rw [aeval_def, eval₂_at_zero]; simp)
    | simp [aeval_def, eval₂_at_zero]
    | (rw [← Polynomial.coeff_zero_eq_aeval_zero]; simp)
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun x : ℝ => Real.exp (aeval x P) := ⟨_, rfl⟩
  rw [← hf]
  have hfd : ∀ x, HasDerivAt f (aeval x (derivative P) * f x) x := by
    intro x
    have h := (Real.hasDerivAt_exp (aeval x P)).comp x (hder P x)
    have e : aeval x (derivative P) * f x
        = Real.exp (aeval x P) * aeval x (derivative P) := by
      simp only [hf]; ring
    rw [e]
    rw [hf]
    exact h
  have hform : ∀ n, ∃ R : ℤ[X], iteratedDeriv n f = fun x => aeval x R * f x := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, ?_⟩
      rw [iteratedDeriv_zero]
      funext x
      simp
    | succ n ih =>
      obtain ⟨R, hR⟩ := ih
      refine ⟨derivative R + R * derivative P, ?_⟩
      rw [iteratedDeriv_succ, hR]
      funext x
      have h : HasDerivAt (fun y => aeval y R * f y)
          (aeval x (derivative R) * f x + aeval x R * (aeval x (derivative P) * f x)) x :=
        (hder R x).mul (hfd x)
      rw [h.deriv]
      simp only [map_add, map_mul]
      ring
  have hdf : ∀ n, Differentiable ℝ (iteratedDeriv n f) := by
    intro n
    obtain ⟨R, hR⟩ := hform n
    rw [hR]
    intro x
    have h : HasDerivAt (fun y => aeval y R * f y)
        (aeval x (derivative R) * f x + aeval x R * (aeval x (derivative P) * f x)) x :=
      (hder R x).mul (hfd x)
    exact h.differentiableAt
  have hu : ∀ n, Differentiable ℝ
      (iteratedDeriv n (fun x : ℝ => aeval x (derivative P))) := by
    intro n
    rw [hu_iter]
    exact fun x => (hder _ x).differentiableAt
  have hj0 : ∀ j : ℕ, iteratedDeriv j (fun x : ℝ => aeval x (derivative P)) 0
      = (((Nat.factorial j : ℤ) * ((j:ℤ)+1) * P.coeff (j+1) : ℤ) : ℝ) := by
    intro j
    have h1 : iteratedDeriv j (fun x : ℝ => aeval x (derivative P)) 0
        = aeval (0:ℝ) ((⇑(derivative (R := ℤ)))^[j] (derivative P)) :=
      congrFun (hu_iter (derivative P) j) 0
    have hc : ((⇑(derivative (R := ℤ)))^[j] (derivative P)).coeff 0
        = (Nat.factorial j : ℤ) * ((j:ℤ)+1) * P.coeff (j+1) := by
      first
      | (rw [Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
          Polynomial.coeff_derivative, nsmul_eq_mul]
         ring)
      | (simp [Polynomial.coeff_iterate_derivative, Polynomial.coeff_derivative,
          Nat.descFactorial_self] <;> ring)
    rw [h1, hcoeff0, hc]
  have hderf : deriv f = fun x => aeval x (derivative P) * f x :=
    funext fun x => (hfd x).deriv
  rw [iteratedDeriv_succ', hderf]
  refine (leib _ _ hu hdf k 0).trans ?_
  apply Finset.sum_congr rfl
  intro j _
  rw [hj0 j]
  push_cast
  ring

lemma even_factorial_mul_succ (j : ℕ) (hj : 1 ≤ j) : Even (Nat.factorial j * (j + 1)) := by
  rcases Nat.even_or_odd j with h | h
  · have h2 : 2 ∣ Nat.factorial j :=
      Nat.dvd_factorial (by norm_num) (by obtain ⟨k, hk⟩ := h; omega)
    exact (even_iff_two_dvd.mpr h2).mul_right _
  · have : Even (j + 1) := h.add_one
    exact this.mul_left _

lemma odd_int_of_rec (a : ℕ → ℤ) (d : ℕ → ℝ) (ha : Odd (a 1)) (h0 : d 0 = 1)
    (hrec : ∀ k : ℕ, d (k + 1) =
      ∑ j ∈ Finset.range (k + 1),
        ((((k.choose j : ℤ) * (Nat.factorial j : ℤ) * ((j : ℤ) + 1) * a (j + 1)) : ℤ) : ℝ) * d (k - j)) :
    ∀ k : ℕ, ∃ n : ℤ, Odd n ∧ d k = n := by
  have key : ∀ k, ∀ m ≤ k, ∃ n : ℤ, Odd n ∧ d m = n := by
    intro k
    induction k with
    | zero =>
      intro m hm
      have : m = 0 := by omega
      subst this
      exact ⟨1, odd_one, by simp [h0]⟩
    | succ k ih =>
      intro m hm
      rcases Nat.lt_or_ge m (k+1) with h | h
      · exact ih m (by omega)
      · have hm' : m = k+1 := by omega
        subst hm'
        have this : ∀ i, ∃ n : ℤ, (i ≤ k → Odd n ∧ d i = n) := by
          intro i
          by_cases hi : i ≤ k
          · obtain ⟨n, hn, e⟩ := ih i hi
            exact ⟨n, fun _ => ⟨hn, e⟩⟩
          · exact ⟨0, fun h => absurd h hi⟩
        choose f hf using this
        have hd : d (k+1) = ((∑ j ∈ Finset.range (k+1),
            (k.choose j : ℤ) * (j.factorial : ℤ) * ((j:ℤ)+1) * a (j+1) * f (k-j) : ℤ) : ℝ) := by
          rw [hrec k, Int.cast_sum]
          apply Finset.sum_congr rfl
          intro j hj
          rw [(hf (k-j) (by omega)).2]
          push_cast
          ring
        refine ⟨_, ?_, hd⟩
        rw [Finset.sum_range_succ']
        apply Even.add_odd
        · apply Finset.sum_induction _ (fun x : ℤ => Even x) (fun _ _ h1 h2 => h1.add h2)
            (⟨0, by simp⟩ : Even (0:ℤ))
          intro i hi
          have h1 := even_factorial_mul_succ (i+1) (by omega)
          have h2 : Even (((i+1).factorial : ℤ) * (((i+1:ℕ):ℤ)+1)) := by
            exact_mod_cast h1
          have h3 := ((h2.mul_left ((k.choose (i+1) : ℤ))).mul_right (a (i+1+1))).mul_right (f (k-(i+1)))
          beta_reduce
          convert h3 using 1 <;> push_cast <;> ring
        · have h := ha.mul (hf k le_rfl).1
          simpa using h
  intro k
  exact key k k le_rfl

theorem putnam_2022_b1
    (P : Polynomial ℤ)
    (b : ℕ → ℝ)
    (Pconst : P.coeff 0 = 0)
    (Podd : Odd (P.coeff 1))
    (hB : ∀ x : ℝ, HasSum (fun i => b i * x ^ i) (Real.exp (aeval x P))) :
    ∀ k : ℕ, b k ≠ 0 := by
  intro k
  rw [taylor_coeff_eq b (fun x : ℝ => Real.exp (aeval x P)) hB k]
  obtain ⟨n, hn, hd⟩ := odd_int_of_rec P.coeff
    (fun k => iteratedDeriv k (fun x : ℝ => Real.exp (aeval x P)) 0) Podd
    (iteratedDeriv_exp_zero P Pconst) (fun k => iteratedDeriv_exp_succ P k) k
  have hd' : iteratedDeriv k (fun x : ℝ => Real.exp (aeval x P)) 0 = n := hd
  rw [hd']
  have hn0 : n ≠ 0 := by
    obtain ⟨m, hm⟩ := hn
    omega
  have hf : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  exact div_ne_zero (by exact_mod_cast hn0) hf

#print axioms putnam_2022_b1
