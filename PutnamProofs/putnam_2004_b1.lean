import Mathlib

open Nat Topology Filter

/--
Let $P(x)=c_nx^n+c_{n-1}x^{n-1}+\cdots+c_0$ be a polynomial with integer coefficients. Suppose that $r$ is a rational number such that $P(r)=0$. Show that the $n$ numbers $c_nr,\,c_nr^2+c_{n-1}r,\,c_nr^3+c_{n-1}r^2+c_{n-2}r,\dots,\,c_nr^n+c_{n-1}r^{n-1}+\cdots+c_1r$ are integers.
-/
-- Multiplying the partial sum by `r^(n-(i+1))` gives the top part of `P(r)`;
-- since `P(r) = 0`, that equals minus the bottom part (coefficients `k â‰¤ n-(i+1)`).
lemma partial_sum_identity (P : Polynomial â„¤) (n : â„•) (r : â„š)
    (hn : P.natDegree = n) (h0 : Polynomial.aeval r P = 0) (i : â„•) (hi : i < n) :
    (âˆ‘ j âˆˆ Finset.range (i + 1), (P.coeff (n - j) : â„š) * r ^ (i + 1 - j)) * r ^ (n - (i + 1))
      = - âˆ‘ k âˆˆ Finset.range (n - (i + 1) + 1), (P.coeff k : â„š) * r ^ k := by
  obtain âŸ¨m, hmâŸ© : âˆƒ m, n = m + (i+1) := âŸ¨n-(i+1), by omegaâŸ©
  subst hm
  have hsub : m + (i+1) - (i+1) = m := by omega
  rw [hsub]
  rw [Polynomial.aeval_eq_sum_range, hn] at h0
  simp only [zsmul_eq_mul] at h0
  have e : m + (i+1) + 1 = (m+1) + (i+1) := by omega
  rw [e, Finset.sum_range_add] at h0
  have key : (âˆ‘ j âˆˆ Finset.range (i + 1), (P.coeff (m + (i+1) - j) : â„š) * r ^ (i + 1 - j)) * r ^ m
      = âˆ‘ x âˆˆ Finset.range (i+1), (P.coeff (m+1+x) : â„š) * r ^ (m+1+x) := by
    rw [Finset.sum_mul]
    refine Eq.trans ?_ (Finset.sum_range_reflect (fun x => (P.coeff (m+1+x) : â„š) * r ^ (m+1+x)) (i+1))
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have e1 : m + 1 + (i + 1 - 1 - j) = m + (i+1) - j := by omega
    have e2 : i + 1 - j + m = m + (i+1) - j := by omega
    rw [e1, mul_assoc, â† pow_add, e2]
  rw [key]
  linarith
lemma den_pow_mul_sum_int (c : â„• â†’ â„¤) (r : â„š) (i n : â„•) :
    âˆƒ z : â„¤, (z : â„š) = (r.den : â„š) ^ (i + 1) *
      âˆ‘ j âˆˆ Finset.range (i + 1), (c (n - j) : â„š) * r ^ (i + 1 - j) := by
  rw [Finset.mul_sum]
  refine âŸ¨âˆ‘ j âˆˆ Finset.range (i+1), c (n-j) * (r.den:â„¤)^j * r.num^(i+1-j), ?_âŸ©
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j â‰¤ i+1 := by have := Finset.mem_range.mp hj; omega
  have hr : (r.den:â„š) * r = r.num := by
    rw [mul_comm]; exact Rat.mul_den_eq_num r
  have h1 : (r.den:â„š)^(i+1) = (r.den:â„š)^j * (r.den:â„š)^(i+1-j) := by
    rw [â† pow_add]; congr 1; omega
  have h2 : (r.den:â„š)^(i+1-j) * r^(i+1-j) = (r.num:â„š)^(i+1-j) := by
    rw [â† mul_pow, hr]
  rw [h1, â† h2]
  ring
lemma num_pow_mul_int (c : â„• â†’ â„¤) (r q : â„š) (m : â„•) (hr : r â‰  0)
    (h : q * r ^ m = - âˆ‘ k âˆˆ Finset.range (m + 1), (c k : â„š) * r ^ k) :
    âˆƒ z : â„¤, (z : â„š) = (r.num : â„š) ^ m * q := by
  refine âŸ¨-âˆ‘ k âˆˆ Finset.range (m+1), c k * r.num^k * (r.den:â„¤)^(m-k), ?_âŸ©
  have ha : (r.num:â„š) = r * r.den := (Rat.mul_den_eq_num r).symm
  have key : âˆ€ k âˆˆ Finset.range (m+1),
      (c k:â„š) * (r.num:â„š)^k * (r.den:â„š)^(m-k) = (r.den:â„š)^m * ((c k:â„š) * r^k) := by
    intro k hk
    have hkm : k â‰¤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hd : (r.den:â„š)^m = (r.den:â„š)^k * (r.den:â„š)^(m-k) := by
      rw [â† pow_add]; congr 1; omega
    rw [ha, mul_pow, hd]
    ring
  push_cast
  rw [Finset.sum_congr rfl key, â† Finset.mul_sum, ha, mul_pow]
  linear_combination (-(r.den:â„š)^m) * h
lemma int_of_coprime_pows (q : â„š) (a b : â„¤) (hab : IsCoprime a b) (k m : â„•)
    (h1 : âˆƒ z : â„¤, (z : â„š) = (b : â„š) ^ k * q)
    (h2 : âˆƒ z : â„¤, (z : â„š) = (a : â„š) ^ m * q) :
    âˆƒ z : â„¤, (z : â„š) = q := by
  obtain âŸ¨z1, hz1âŸ© := h1
  obtain âŸ¨z2, hz2âŸ© := h2
  obtain âŸ¨u, v, huvâŸ© := IsCoprime.pow (m := m) (n := k) hab
  refine âŸ¨u * z2 + v * z1, ?_âŸ©
  have h : ((u * a^m + v * b^k : â„¤) : â„š) = 1 := by exact_mod_cast huv
  push_cast at h
  push_cast
  rw [hz1, hz2]
  linear_combination q * h

lemma rat_num_den_coprime (r : â„š) : IsCoprime r.num (r.den : â„¤) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  first
    | exact r.reduced
    | simpa [Int.gcd] using r.reduced

theorem putnam_2004_b1
    (n : â„•)
    (P : Polynomial â„¤)
    (r : â„š)
    (Pdeg : P.degree = n)
    (Preq0 : Polynomial.aeval r P = 0)
    : âˆ€ i âˆˆ Finset.range n, âˆƒ m : â„¤, m = âˆ‘ j âˆˆ Finset.range (i + 1), (P.coeff (n - j) * r ^ (i + 1 - j)) := by
  intro i hi
  rw [Finset.mem_range] at hi
  have hn : P.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some Pdeg
  by_cases hr : r = 0
  Â· refine âŸ¨0, ?_âŸ©
    subst hr
    rw [Int.cast_zero]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    rw [zero_pow (by omega), mul_zero]
  Â· obtain âŸ¨z1, hz1âŸ© := den_pow_mul_sum_int P.coeff r i n
    have hB : âˆƒ z : â„¤, (z : â„š) = (((r.den : â„¤)) : â„š) ^ (i + 1) *
        âˆ‘ j âˆˆ Finset.range (i + 1), (P.coeff (n - j) : â„š) * r ^ (i + 1 - j) :=
      âŸ¨z1, by rw [Int.cast_natCast]; exact hz1âŸ©
    have hA := partial_sum_identity P n r hn Preq0 i hi
    have hC := num_pow_mul_int P.coeff r _ (n - (i + 1)) hr hA
    exact int_of_coprime_pows _ r.num (r.den : â„¤) (rat_num_den_coprime r)
      (i + 1) (n - (i + 1)) hB hC

#print axioms putnam_2004_b1
