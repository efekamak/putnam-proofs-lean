import Mathlib

open Filter Topology

-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2021_a6_solution : Prop := True
/--
Let $P(x)$ be a polynomial whose coefficients are all either $0$ or $1$. Suppose that $P(x)$ can be written as a product of two nonconstant polynomials with integer coefficients. Does it follow that $P(2)$ is a composite integer?
-/
-- Odlyzko–Poonen: complex roots of a nonzero 0/1 polynomial have real part < 3/2.
lemma root_re_lt (P : Polynomial ℤ) (hP : ∀ n : ℕ, P.coeff n = 0 ∨ P.coeff n = 1)
    (hne : P ≠ 0) (z : ℂ) (hz : Polynomial.aeval z P = 0) : z.re < 3 / 2 := by
  have key : ∀ (w : ℂ), ‖w‖^2 ≤ 2/3 * w.re → ∀ (c : ℕ → ℝ), (∀ m, 0 ≤ c m) →
      (∀ m, c m ≤ 1) → ∀ N : ℕ,
      0 < 1 + ∑ m ∈ Finset.range N, c m * (w^(m+1)).re := by
    intro w h c hc0 hc1 N
    have hρ0 : 0 ≤ ‖w‖ := norm_nonneg _
    have hxle : w.re ≤ ‖w‖ := (le_abs_self _).trans (Complex.abs_re_le_norm w)
    have hxnn : 0 ≤ w.re := by nlinarith [sq_nonneg ‖w‖]
    have hρ23 : ‖w‖ ≤ 2/3 := by
      by_contra hh
      push_neg at hh
      nlinarith [mul_pos (sub_pos.2 hh) (by linarith : (0:ℝ) < ‖w‖)]
    have hb : ∀ (k m : ℕ), -‖w‖^k ≤ c m * (w^k).re := by
      intro k m
      have h1 : -‖w‖^k ≤ (w^k).re := by
        have := Complex.abs_re_le_norm (w^k)
        rw [norm_pow] at this
        linarith [neg_abs_le ((w^k).re)]
      have h2 : 0 ≤ ‖w‖^k := by positivity
      nlinarith [mul_nonneg (hc0 m) (by linarith : 0 ≤ (w^k).re + ‖w‖^k),
        mul_nonneg (sub_nonneg.2 (hc1 m)) h2]
    have hG : ∀ n : ℕ, ∑ m ∈ Finset.range n, ‖w‖^m ≤ 3 := by
      intro n
      have h1 : ∀ n : ℕ, (1 - ‖w‖) * ∑ m ∈ Finset.range n, ‖w‖^m = 1 - ‖w‖^n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
      have h1n := h1 n
      have hp : 0 ≤ ‖w‖^n := by positivity
      have hs : 0 ≤ ∑ m ∈ Finset.range n, ‖w‖^m :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - ‖w‖ - 1/3) hs]
    have hsum : ∀ N' : ℕ, ∑ m ∈ Finset.range (N'+2), c m * (w^(m+1)).re
        = ∑ m ∈ Finset.range N', c (m+2) * (w^(m+2+1)).re + c 1 * (w^2).re + c 0 * w.re := by
      intro N'
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] <;> simp only [zero_add, pow_one] <;> rfl
    have hw2 : (w^2).re = w.re^2 - w.im^2 := by
      rw [pow_two, Complex.mul_re]; ring
    have hnorm : ‖w‖^2 = w.re^2 + w.im^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hρ2 : ‖w‖^2 ≤ 4/9 := by nlinarith
    have hρ3 : ‖w‖^3 ≤ 2/3 * ‖w‖^2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hρ23) (sq_nonneg ‖w‖)]
    have hρ3' : 0 ≤ ‖w‖^3 := by positivity
    by_cases hN : N < 2
    · interval_cases N
      · simp
      · rw [Finset.sum_range_one]
        have e : (w^(0+1)).re = w.re := by simp
        rw [e]
        nlinarith [mul_nonneg (hc0 0) hxnn]
    · push_neg at hN
      obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hN
      have e := hsum N'
      have htail : ∑ m ∈ Finset.range N', -(‖w‖^3 * ‖w‖^m)
          ≤ ∑ m ∈ Finset.range N', c (m+2) * (w^(m+2+1)).re :=
        Finset.sum_le_sum (fun m _ => by
          have h1 := hb (m+2+1) (m+2)
          have e2 : ‖w‖^(m+2+1) = ‖w‖^3 * ‖w‖^m := by ring
          linarith)
      have hneg : ∑ m ∈ Finset.range N', -(‖w‖^3 * ‖w‖^m)
          = -(‖w‖^3 * ∑ m ∈ Finset.range N', ‖w‖^m) := by
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      have hGN := hG N'
      have hT : -(3 * ‖w‖^3) ≤ ∑ m ∈ Finset.range N', c (m+2) * (w^(m+2+1)).re := by
        nlinarith [mul_nonneg hρ3' (sub_nonneg.2 hGN)]
      have h0 := mul_nonneg (hc0 0) hxnn
      by_cases h2 : 0 ≤ (w^2).re
      · have h1 := mul_nonneg (hc0 1) h2
        linarith
      · push_neg at h2
        have hx13 : w.re ≤ 1/3 := by
          by_contra hh
          push_neg at hh
          nlinarith [mul_pos (by linarith : (0:ℝ) < w.re) (sub_pos.2 hh)]
        have hρ2' : ‖w‖^2 ≤ 2/9 := by linarith
        have h1 := hb 2 1
        linarith
  by_contra hcon
  push_neg at hcon
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at hcon
  have hq : 0 < Complex.normSq z := Complex.normSq_pos.2 hz0
  have hzw : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
  have hwre : (z⁻¹).re = z.re / Complex.normSq z := Complex.inv_re z
  have hwn : ‖z⁻¹‖^2 = (Complex.normSq z)⁻¹ := by
    rw [Complex.sq_norm, map_inv₀]
  have hcond : ‖z⁻¹‖^2 ≤ 2/3 * (z⁻¹).re := by
    have hdiv : z.re / Complex.normSq z = z.re * (Complex.normSq z)⁻¹ := div_eq_mul_inv _ _
    rw [hwn, hwre, hdiv]
    have hqi : 0 < (Complex.normSq z)⁻¹ := inv_pos.2 hq
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2/3*z.re - 1) hqi.le]
  generalize z⁻¹ = w at hzw hcond
  have hlead : P.coeff P.natDegree = 1 := by
    have h0 : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hne
    rcases hP P.natDegree with h | h
    · exact absurd h h0
    · exact h
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at hz
  simp only [eq_intCast] at hz
  generalize P.natDegree = d at hz hlead
  have hlead' : ((P.coeff d : ℤ) : ℝ) = 1 := by rw [hlead]; norm_num
  have hzpow : ∀ m : ℕ, m ≤ d → z^(d-m) * w^d = w^m := by
    intro m hm
    have hd : d = (d-m) + m := by omega
    calc z^(d-m) * w^d = z^(d-m) * (w^(d-m) * w^m) := by rw [← pow_add, ← hd]
      _ = (z*w)^(d-m) * w^m := by rw [mul_pow]; ring
      _ = w^m := by rw [hzw]; simp
  have h1 : ∑ m ∈ Finset.range (d+1), (P.coeff (d-m) : ℂ) * w^m = 0 := by
    have h2 : ∑ i ∈ Finset.range (d+1), (P.coeff i : ℂ) * z^i * w^d = 0 := by
      rw [← Finset.sum_mul, hz, zero_mul]
    have h3 := Finset.sum_range_reflect (fun i => (P.coeff i : ℂ) * z^i * w^d) (d+1)
    calc ∑ m ∈ Finset.range (d+1), (P.coeff (d-m) : ℂ) * w^m
        = ∑ j ∈ Finset.range (d+1), (P.coeff (d+1-1-j) : ℂ) * z^(d+1-1-j) * w^d := by
          refine Finset.sum_congr rfl (fun m hm => ?_)
          have hm' : m ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
          have e : d+1-1-m = d-m := by omega
          rw [e, mul_assoc, hzpow m hm']
      _ = ∑ j ∈ Finset.range (d+1), (P.coeff j : ℂ) * z^j * w^d := h3
      _ = 0 := h2
  have hre : (∑ m ∈ Finset.range (d+1), (P.coeff (d-m) : ℂ) * w^m).re
      = ∑ m ∈ Finset.range (d+1), ((P.coeff (d-m) : ℤ) : ℝ) * (w^m).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have e : ((P.coeff (d-m) : ℤ) : ℂ) = (((P.coeff (d-m) : ℤ) : ℝ) : ℂ) := by simp
    rw [e, Complex.re_ofReal_mul]
  rw [h1, Complex.zero_re, Finset.sum_range_succ'] at hre
  simp only [Nat.sub_zero, pow_zero, Complex.one_re, mul_one] at hre
  rw [hlead'] at hre
  have hc : ∀ m : ℕ, 0 ≤ ((P.coeff (d-(m+1)) : ℤ) : ℝ) ∧ ((P.coeff (d-(m+1)) : ℤ) : ℝ) ≤ 1 := by
    intro m
    rcases hP (d-(m+1)) with h | h <;> simp [h]
  have hk : 0 < 1 + ∑ m ∈ Finset.range d, ((P.coeff (d-(m+1)) : ℤ) : ℝ) * (w^(m+1)).re :=
    key w hcond (fun m => ((P.coeff (d-(m+1)) : ℤ) : ℝ)) (fun m => (hc m).1)
      (fun m => (hc m).2) d
  linarith
theorem abs_eval_one_lt_abs_eval_two_aux_placeholder : True := trivial

lemma abs_eval_one_lt_abs_eval_two (Q : Polynomial ℤ) (hdeg : 0 < Q.degree)
    (hroots : ∀ z : ℂ, Polynomial.aeval z Q = 0 → z.re < 3 / 2) :
    |Q.eval 1| < |Q.eval 2| := by
  obtain ⟨P, hPdef⟩ : ∃ P : Polynomial ℂ, P = Q.map (algebraMap ℤ ℂ) := ⟨_, rfl⟩
  have hQpos : 0 < Q.natDegree := Polynomial.natDegree_pos_iff_degree_pos.2 hdeg
  have hPdeg : P.natDegree = Q.natDegree := by
    rw [hPdef]
    exact Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℂ)) Q
  have hPne : P ≠ 0 := by
    intro h
    rw [h] at hPdeg
    simp at hPdeg
    omega
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hPne
  have hcard : Multiset.card P.roots = P.natDegree := by
    first
    | exact (Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits P))
    | exact (IsAlgClosed.splits P) |> fun h => (Polynomial.splits_iff_card_roots.1 h)
    | simpa using (Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits P)).symm
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hev : ∀ z : ℂ, P.eval z
      = P.leadingCoeff * ((P.roots.map (fun a => z - a)).prod) := by
    intro z
    have := congrArg (Polynomial.eval z) hfac
    rw [← this]
    simp [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def]
  have hall : ∀ b ∈ P.roots, b.re < 3 / 2 := by
    intro b hb
    have hb' := (Polynomial.mem_roots'.1 hb).2
    apply hroots
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← hPdef]
    exact hb'
  have step : ∀ a : ℂ, a.re < 3 / 2 → ‖(1:ℂ) - a‖ < ‖(2:ℂ) - a‖ := by
    intro a ha
    have h1 : ‖(1:ℂ) - a‖ ^ 2 < ‖(2:ℂ) - a‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      nlinarith
    by_contra h
    push_neg at h
    have := pow_le_pow_left₀ (norm_nonneg _) h 2
    linarith
  have key : ∀ s : Multiset ℂ, (∀ a ∈ s, a.re < 3 / 2) →
      ‖(s.map (fun a => (1:ℂ) - a)).prod‖ ≤ ‖(s.map (fun a => (2:ℂ) - a)).prod‖ ∧
      0 < ‖(s.map (fun a => (2:ℂ) - a)).prod‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro h
      have ha := h a (Multiset.mem_cons_self a s)
      obtain ⟨h1, h2⟩ := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
      have hs := step a ha
      simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact ⟨mul_le_mul hs.le h1 (norm_nonneg _) (norm_nonneg _),
        mul_pos (lt_of_le_of_lt (norm_nonneg _) hs) h2⟩
  have hne : P.roots ≠ 0 := by
    intro h
    rw [h] at hcard
    simp at hcard
    omega
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
  have hstrict : ‖(P.roots.map (fun a => (1:ℂ) - a)).prod‖
      < ‖(P.roots.map (fun a => (2:ℂ) - a)).prod‖ := by
    rw [ht]
    rw [ht] at hall
    obtain ⟨h1, h2⟩ := key t (fun b hb => hall b (Multiset.mem_cons_of_mem hb))
    have hs := step a (hall a (Multiset.mem_cons_self a t))
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      (mul_lt_mul_of_pos_right hs h2)
  have hlt : ‖P.eval 1‖ < ‖P.eval 2‖ := by
    rw [hev 1, hev 2, norm_mul, norm_mul]
    exact mul_lt_mul_of_pos_left hstrict (norm_pos_iff.2 hlc)
  have e1 : P.eval 1 = ((Q.eval 1 : ℤ) : ℂ) := by
    rw [hPdef, Polynomial.eval_map]
    have := Polynomial.eval₂_at_apply (p := Q) (algebraMap ℤ ℂ) (1:ℤ)
    simpa using this
  have e2 : P.eval 2 = ((Q.eval 2 : ℤ) : ℂ) := by
    rw [hPdef, Polynomial.eval_map]
    have := Polynomial.eval₂_at_apply (p := Q) (algebraMap ℤ ℂ) (2:ℤ)
    simpa using this
  rw [e1, e2] at hlt
  have : |((Q.eval 1 : ℤ) : ℝ)| < |((Q.eval 2 : ℤ) : ℝ)| := by simpa using hlt
  exact_mod_cast this
lemma eval_one_ne_zero (P : Polynomial ℤ) (hP : ∀ n : ℕ, P.coeff n = 0 ∨ P.coeff n = 1)
    (hne : P ≠ 0) : P.eval 1 ≠ 0 := by
  intro h
  have h1 : P.eval 1 = ∑ i ∈ Finset.range (P.natDegree+1), P.coeff i := by
    rw [Polynomial.eval_eq_sum_range]; simp
  have hlead : P.coeff P.natDegree = 1 := by
    rcases hP P.natDegree with h0 | h0
    · exact absurd h0 (Polynomial.leadingCoeff_ne_zero.mpr hne)
    · exact h0
  have hle : P.coeff P.natDegree ≤ ∑ i ∈ Finset.range (P.natDegree+1), P.coeff i :=
    Finset.single_le_sum (f := fun i => P.coeff i)
      (fun i _ => by rcases hP i with h | h <;> rw [h] <;> norm_num)
      (Finset.self_mem_range_succ _)
  omega
lemma not_prime_mul (a b : ℤ) (ha : 2 ≤ |a|) (hb : 2 ≤ |b|) : ¬ Prime (a * b) := by
  intro h
  rcases h.irreducible.isUnit_or_isUnit rfl with h1 | h1
  · rcases Int.isUnit_iff.mp h1 with h | h
    · rw [h] at ha; norm_num at ha
    · rw [h] at ha; norm_num at ha
  · rcases Int.isUnit_iff.mp h1 with h | h
    · rw [h] at hb; norm_num at hb
    · rw [h] at hb; norm_num at hb

theorem putnam_2021_a6 :
  (∀ P, (∀ n : ℕ, P.coeff n = 0 ∨ P.coeff n = 1) →
    (∃ Q R : Polynomial ℤ, Q.degree > 0 ∧ R.degree > 0 ∧ P = Q * R) →
    (P.eval 2 ≠ 0 ∧ P.eval 2 ≠ 1 ∧ ¬Prime (P.eval 2)))
  ↔ putnam_2021_a6_solution := by
  refine iff_of_true ?_ trivial
  intro P hcoef ⟨Q, R, hQ, hR, hPQR⟩
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ
  have hR0 : R ≠ 0 := by rintro rfl; simp at hR
  have hP0 : P ≠ 0 := by rw [hPQR]; exact mul_ne_zero hQ0 hR0
  have h1 := eval_one_ne_zero P hcoef hP0
  have hroots := root_re_lt P hcoef hP0
  have hQroots : ∀ z : ℂ, Polynomial.aeval z Q = 0 → z.re < 3 / 2 := by
    intro z hz; apply hroots; rw [hPQR, map_mul, hz, zero_mul]
  have hRroots : ∀ z : ℂ, Polynomial.aeval z R = 0 → z.re < 3 / 2 := by
    intro z hz; apply hroots; rw [hPQR, map_mul, hz, mul_zero]
  have hQ1 : Q.eval 1 ≠ 0 := by
    intro h; apply h1; rw [hPQR, Polynomial.eval_mul, h, zero_mul]
  have hR1 : R.eval 1 ≠ 0 := by
    intro h; apply h1; rw [hPQR, Polynomial.eval_mul, h, mul_zero]
  have hQ2 : 2 ≤ |Q.eval 2| := by
    have h₁ := abs_eval_one_lt_abs_eval_two Q hQ hQroots
    have h₂ : 1 ≤ |Q.eval 1| := Int.one_le_abs hQ1
    linarith
  have hR2 : 2 ≤ |R.eval 2| := by
    have h₁ := abs_eval_one_lt_abs_eval_two R hR hRroots
    have h₂ : 1 ≤ |R.eval 1| := Int.one_le_abs hR1
    linarith
  have hP2 : P.eval 2 = Q.eval 2 * R.eval 2 := by rw [hPQR, Polynomial.eval_mul]
  have habs : 4 ≤ |P.eval 2| := by
    rw [hP2, abs_mul]; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro h; rw [h] at habs; norm_num at habs
  · intro h; rw [h] at habs; norm_num at habs
  · rw [hP2]; exact not_prime_mul _ _ hQ2 hR2

#print axioms putnam_2021_a6
