import Mathlib

open Nat Topology Filter

/--
Let $P(x)=c_nx^n+c_{n-1}x^{n-1}+\cdots+c_0$ be a polynomial with integer coefficients. Suppose that $r$ is a rational number such that $P(r)=0$. Show that the $n$ numbers $c_nr,\,c_nr^2+c_{n-1}r,\,c_nr^3+c_{n-1}r^2+c_{n-2}r,\dots,\,c_nr^n+c_{n-1}r^{n-1}+\cdots+c_1r$ are integers.
-/
-- Multiplying the partial sum by `r^(n-(i+1))` gives the top part of `P(r)`;
-- since `P(r) = 0`, that equals minus the bottom part (coefficients `k ≤ n-(i+1)`).
lemma partial_sum_identity (P : Polynomial ℤ) (n : ℕ) (r : ℚ)
    (hn : P.natDegree = n) (h0 : Polynomial.aeval r P = 0) (i : ℕ) (hi : i < n) :
    (∑ j ∈ Finset.range (i + 1), (P.coeff (n - j) : ℚ) * r ^ (i + 1 - j)) * r ^ (n - (i + 1))
      = - ∑ k ∈ Finset.range (n - (i + 1) + 1), (P.coeff k : ℚ) * r ^ k := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + (i+1) := ⟨n-(i+1), by omega⟩
  subst hm
  have hsub : m + (i+1) - (i+1) = m := by omega
  rw [hsub]
  rw [Polynomial.aeval_eq_sum_range, hn] at h0
  simp only [zsmul_eq_mul] at h0
  have e : m + (i+1) + 1 = (m+1) + (i+1) := by omega
  rw [e, Finset.sum_range_add] at h0
  have key : (∑ j ∈ Finset.range (i + 1), (P.coeff (m + (i+1) - j) : ℚ) * r ^ (i + 1 - j)) * r ^ m
      = ∑ x ∈ Finset.range (i+1), (P.coeff (m+1+x) : ℚ) * r ^ (m+1+x) := by
    rw [Finset.sum_mul]
    refine Eq.trans ?_ (Finset.sum_range_reflect (fun x => (P.coeff (m+1+x) : ℚ) * r ^ (m+1+x)) (i+1))
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have e1 : m + 1 + (i + 1 - 1 - j) = m + (i+1) - j := by omega
    have e2 : i + 1 - j + m = m + (i+1) - j := by omega
    rw [e1, mul_assoc, ← pow_add, e2]
  rw [key]
  linarith
lemma den_pow_mul_sum_int (c : ℕ → ℤ) (r : ℚ) (i n : ℕ) :
    ∃ z : ℤ, (z : ℚ) = (r.den : ℚ) ^ (i + 1) *
      ∑ j ∈ Finset.range (i + 1), (c (n - j) : ℚ) * r ^ (i + 1 - j) := by
  rw [Finset.mul_sum]
  refine ⟨∑ j ∈ Finset.range (i+1), c (n-j) * (r.den:ℤ)^j * r.num^(i+1-j), ?_⟩
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ i+1 := by have := Finset.mem_range.mp hj; omega
  have hr : (r.den:ℚ) * r = r.num := by
    rw [mul_comm]; exact Rat.mul_den_eq_num r
  have h1 : (r.den:ℚ)^(i+1) = (r.den:ℚ)^j * (r.den:ℚ)^(i+1-j) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (r.den:ℚ)^(i+1-j) * r^(i+1-j) = (r.num:ℚ)^(i+1-j) := by
    rw [← mul_pow, hr]
  rw [h1, ← h2]
  ring
lemma num_pow_mul_int (c : ℕ → ℤ) (r q : ℚ) (m : ℕ) (hr : r ≠ 0)
    (h : q * r ^ m = - ∑ k ∈ Finset.range (m + 1), (c k : ℚ) * r ^ k) :
    ∃ z : ℤ, (z : ℚ) = (r.num : ℚ) ^ m * q := by
  refine ⟨-∑ k ∈ Finset.range (m+1), c k * r.num^k * (r.den:ℤ)^(m-k), ?_⟩
  have ha : (r.num:ℚ) = r * r.den := (Rat.mul_den_eq_num r).symm
  have key : ∀ k ∈ Finset.range (m+1),
      (c k:ℚ) * (r.num:ℚ)^k * (r.den:ℚ)^(m-k) = (r.den:ℚ)^m * ((c k:ℚ) * r^k) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hd : (r.den:ℚ)^m = (r.den:ℚ)^k * (r.den:ℚ)^(m-k) := by
      rw [← pow_add]; congr 1; omega
    rw [ha, mul_pow, hd]
    ring
  push_cast
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, ha, mul_pow]
  linear_combination (-(r.den:ℚ)^m) * h
lemma int_of_coprime_pows (q : ℚ) (a b : ℤ) (hab : IsCoprime a b) (k m : ℕ)
    (h1 : ∃ z : ℤ, (z : ℚ) = (b : ℚ) ^ k * q)
    (h2 : ∃ z : ℤ, (z : ℚ) = (a : ℚ) ^ m * q) :
    ∃ z : ℤ, (z : ℚ) = q := by
  obtain ⟨z1, hz1⟩ := h1
  obtain ⟨z2, hz2⟩ := h2
  obtain ⟨u, v, huv⟩ := IsCoprime.pow (m := m) (n := k) hab
  refine ⟨u * z2 + v * z1, ?_⟩
  have h : ((u * a^m + v * b^k : ℤ) : ℚ) = 1 := by exact_mod_cast huv
  push_cast at h
  push_cast
  rw [hz1, hz2]
  linear_combination q * h

lemma rat_num_den_coprime (r : ℚ) : IsCoprime r.num (r.den : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  first
    | exact r.reduced
    | simpa [Int.gcd] using r.reduced

theorem putnam_2004_b1
    (n : ℕ)
    (P : Polynomial ℤ)
    (r : ℚ)
    (Pdeg : P.degree = n)
    (Preq0 : Polynomial.aeval r P = 0)
    : ∀ i ∈ Finset.range n, ∃ m : ℤ, m = ∑ j ∈ Finset.range (i + 1), (P.coeff (n - j) * r ^ (i + 1 - j)) := by
  intro i hi
  rw [Finset.mem_range] at hi
  have hn : P.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some Pdeg
  by_cases hr : r = 0
  · refine ⟨0, ?_⟩
    subst hr
    rw [Int.cast_zero]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    rw [zero_pow (by omega), mul_zero]
  · obtain ⟨z1, hz1⟩ := den_pow_mul_sum_int P.coeff r i n
    have hB : ∃ z : ℤ, (z : ℚ) = (((r.den : ℤ)) : ℚ) ^ (i + 1) *
        ∑ j ∈ Finset.range (i + 1), (P.coeff (n - j) : ℚ) * r ^ (i + 1 - j) :=
      ⟨z1, by rw [Int.cast_natCast]; exact hz1⟩
    have hA := partial_sum_identity P n r hn Preq0 i hi
    have hC := num_pow_mul_int P.coeff r _ (n - (i + 1)) hr hA
    exact int_of_coprime_pows _ r.num (r.den : ℤ) (rat_num_den_coprime r)
      (i + 1) (n - (i + 1)) hB hC

#print axioms putnam_2004_b1
