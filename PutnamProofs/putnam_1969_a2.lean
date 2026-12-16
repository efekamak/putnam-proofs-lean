import Mathlib

open Matrix Filter Topology Set Nat

/--
Let $D_n$ be the determinant of the $n$ by $n$ matrix whose value in the $i$th row and $j$th column is $|i-j|$. Show that $D_n = (-1)^{n-1} * (n-1) * (2^{n-2}).$
-/
-- Core fact: the determinant of the `(m+2) Ã— (m+2)` matrix `|i - j|`.
lemma abs_diff_matrix_det (m : â„•) :
    (Matrix.of (fun (i j : Fin (m + 2)) => |(i : â„) - (j : â„)|)).det
      = (-1 : â„) ^ (m + 1) * ((m : â„) + 1) * (2 : â„) ^ m := by
  suffices key : âˆ€ A : Matrix (Fin (m+2)) (Fin (m+2)) â„,
      (âˆ€ i j, A i j = |((i:â„•):â„) - ((j:â„•):â„)|) â†’
      A.det = (-1 : â„) ^ (m + 1) * ((m : â„) + 1) * (2 : â„) ^ m by
    exact key _ (fun i j => rfl)
  intro A hA
  have hlast : âˆ€ i : Fin (m+2), i = Fin.last (m+1) â†” (i:â„•) = m+1 := by
    intro i
    constructor
    Â· intro h
      simp [h]
    Â· intro h
      apply Fin.ext
      simp [h]
  have hlow : âˆ€ M : Matrix (Fin (m+2)) (Fin (m+2)) â„, (âˆ€ i j : Fin (m+2), i < j â†’ M i j = 0) â†’
      M.det = âˆ i, M i i := by
    intro M h
    first
      | exact Matrix.det_of_lowerTriangular M (fun i j hij => h i j hij)
      | exact Matrix.det_of_lowerTriangular (fun i j hij => h i j hij)
      | exact Matrix.det_of_lowerTriangular M (fun i j hij => h i j (OrderDual.toDual_lt_toDual.mp hij))
  have hupp : âˆ€ M : Matrix (Fin (m+2)) (Fin (m+2)) â„, (âˆ€ i j : Fin (m+2), j < i â†’ M i j = 0) â†’
      M.det = âˆ i, M i i := by
    intro M h
    first
      | exact Matrix.det_of_upperTriangular (fun i j hij => h i j hij)
      | exact Matrix.det_of_upperTriangular M (fun i j hij => h i j hij)
  obtain âŸ¨g, hgâŸ© : âˆƒ g : â„• â†’ â„, âˆ€ n, g n = if n = 0 then (m:â„) + 1 else if n = m + 1 then -1 else -2 :=
    âŸ¨fun n => if n = 0 then (m:â„) + 1 else if n = m + 1 then -1 else -2, fun _ => rflâŸ©
  obtain âŸ¨L, hLâŸ© : âˆƒ L : Matrix (Fin (m+2)) (Fin (m+2)) â„, âˆ€ i k,
      L i k = (if k = i then 1 else 0) - (if (k:â„•) + 1 = (i:â„•) then 1 else 0) :=
    âŸ¨Matrix.of fun i k => (if k = i then 1 else 0) - (if (k:â„•) + 1 = (i:â„•) then 1 else 0),
      fun _ _ => rflâŸ©
  obtain âŸ¨R, hRâŸ© : âˆƒ R : Matrix (Fin (m+2)) (Fin (m+2)) â„, âˆ€ k j,
      R k j = (if k = j then 1 else 0) +
        (if k = Fin.last (m+1) âˆ§ j â‰  Fin.last (m+1) then 1 else 0) :=
    âŸ¨Matrix.of fun k j => (if k = j then 1 else 0) +
        (if k = Fin.last (m+1) âˆ§ j â‰  Fin.last (m+1) then 1 else 0), fun _ _ => rflâŸ©
  have hLlow : âˆ€ i j : Fin (m+2), i < j â†’ L i j = 0 := by
    intro i j hij
    have hv : (i:â„•) < (j:â„•) := hij
    have h1 : Â¬ (j = i) := hij.ne'
    have h2 : Â¬ ((j:â„•) + 1 = (i:â„•)) := by omega
    rw [hL, if_neg h1, if_neg h2, sub_zero]
  have hLdet : L.det = 1 := by
    rw [hlow L hLlow]
    apply Finset.prod_eq_one
    intro i _
    have h1 : i = i := rfl
    have h2 : Â¬ ((i:â„•) + 1 = (i:â„•)) := by omega
    rw [hL, if_pos h1, if_neg h2, sub_zero]
  have hRlow : âˆ€ i j : Fin (m+2), i < j â†’ R i j = 0 := by
    intro i j hij
    have hv : (i:â„•) < (j:â„•) := hij
    have h1 : Â¬ (i = j) := hij.ne
    have h2 : Â¬ (i = Fin.last (m+1) âˆ§ j â‰  Fin.last (m+1)) := by
      rintro âŸ¨h, _âŸ©
      have h3 := (hlast i).mp h
      have h4 := j.isLt
      omega
    rw [hR, if_neg h1, if_neg h2, add_zero]
  have hRdet : R.det = 1 := by
    rw [hlow R hRlow]
    apply Finset.prod_eq_one
    intro i _
    have h1 : i = i := rfl
    have h2 : Â¬ (i = Fin.last (m+1) âˆ§ i â‰  Fin.last (m+1)) := fun h => h.2 h.1
    rw [hR, if_pos h1, if_neg h2, add_zero]
  have hCR : âˆ€ (C : Matrix (Fin (m+2)) (Fin (m+2)) â„) (i j : Fin (m+2)),
      (C * R) i j = C i j + (if j = Fin.last (m+1) then 0 else C i (Fin.last (m+1))) := by
    intro C i j
    simp only [Matrix.mul_apply, hR, mul_add, Finset.sum_add_distrib]
    by_cases hj : j = Fin.last (m+1)
    Â· simp [hj]
    Â· simp [hj]
  have hC : âˆ€ i j : Fin (m+2), (L * A) i j = |((i:â„•):â„) - ((j:â„•):â„)| -
      (if (i:â„•) = 0 then 0 else |((i:â„•):â„) - 1 - ((j:â„•):â„)|) := by
    intro i j
    have e : (L * A) i j = âˆ‘ k : Fin (m+2), ((if k = i then (1:â„) else 0) -
        (if (k:â„•)+1 = (i:â„•) then (1:â„) else 0)) * |((k:â„•):â„) - ((j:â„•):â„)| := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [hL, hA]
    have h1 : âˆ‘ k : Fin (m+2), (if k = i then (1:â„) else 0) * |((k:â„•):â„) - ((j:â„•):â„)|
        = |((i:â„•):â„) - ((j:â„•):â„)| := by simp
    have h2 : âˆ‘ k : Fin (m+2), (if (k:â„•)+1 = (i:â„•) then (1:â„) else 0) * |((k:â„•):â„) - ((j:â„•):â„)|
        = (if (i:â„•) = 0 then 0 else |((i:â„•):â„) - 1 - ((j:â„•):â„)|) := by
      by_cases hi : (i:â„•) = 0
      Â· rw [if_pos hi]
        apply Finset.sum_eq_zero
        intro k _
        have hn : Â¬ ((k:â„•)+1 = (i:â„•)) := by omega
        rw [if_neg hn, zero_mul]
      Â· rw [if_neg hi]
        obtain âŸ¨t, htâŸ© : âˆƒ t, (i:â„•) = t + 1 := âŸ¨(i:â„•) - 1, by omegaâŸ©
        have htl : t < m + 2 := by have := i.isLt; omega
        have e2 : ((i:â„•):â„) = (t:â„) + 1 := by rw [ht, Nat.cast_add, Nat.cast_one]
        have h4 : âˆ€ k : Fin (m+2), (if (k:â„•)+1 = (i:â„•) then (1:â„) else 0) * |((k:â„•):â„) - ((j:â„•):â„)|
            = if k = âŸ¨t, htlâŸ© then |(t:â„) - ((j:â„•):â„)| else 0 := by
          intro k
          by_cases hk : k = âŸ¨t, htlâŸ©
          Â· have hk' : (k:â„•) = t := congrArg Fin.val hk
            have hk2 : (k:â„•) + 1 = (i:â„•) := by omega
            rw [if_pos hk2, if_pos hk, one_mul, hk']
          Â· have hn : Â¬ ((k:â„•) + 1 = (i:â„•)) := by
              intro h
              apply hk
              apply Fin.ext
              show (k:â„•) = t
              omega
            rw [if_neg hn, if_neg hk, zero_mul]
        rw [Finset.sum_congr rfl (fun k _ => h4 k), Finset.sum_ite_eq']
        rw [if_pos (Finset.mem_univ (âŸ¨t, htlâŸ© : Fin (m+2))), e2]
        congr 1
        ring
    rw [e]
    simp only [_root_.sub_mul, Finset.sum_sub_distrib]
    linarith [h1, h2]
  have hCl : âˆ€ i : Fin (m+2), (L * A) i (Fin.last (m+1)) = |((i:â„•):â„) - ((m:â„)+1)| -
      (if (i:â„•) = 0 then 0 else |((i:â„•):â„) - 1 - ((m:â„)+1)|) := by
    intro i
    have h := hC i (Fin.last (m+1))
    rw [Fin.val_last] at h
    push_cast at h
    exact h
  have key1 : âˆ€ x y M : â„, y + 1 â‰¤ x â†’ x â‰¤ M + 1 â†’
      |x - y| - |x - 1 - y| + (|x - (M+1)| - |x - 1 - (M+1)|) = 0 := by
    intro x y M h1 h2
    have e1 : |x - y| = x - y := abs_of_nonneg (by linarith)
    have e2 : |x - 1 - y| = x - 1 - y := abs_of_nonneg (by linarith)
    have e3 : |x - (M+1)| = M + 1 - x := by
      have h' : x - (M+1) â‰¤ 0 := by linarith
      rw [abs_of_nonpos h']; ring
    have e4 : |x - 1 - (M+1)| = M + 2 - x := by
      have h' : x - 1 - (M+1) â‰¤ 0 := by linarith
      rw [abs_of_nonpos h']; ring
    linarith
  have k3 : âˆ€ x M : â„, x + 1 â‰¤ M + 1 â†’
      |x - x| - |x - 1 - x| + (|x - (M+1)| - |x - 1 - (M+1)|) = -2 := by
    intro x M h
    have e1 : |x - x| = 0 := by simp
    have e2 : |x - 1 - x| = 1 := by
      have : x - 1 - x = -1 := by ring
      rw [this, abs_neg, abs_one]
    have e3 : |x - (M+1)| = M + 1 - x := by
      have h' : x - (M+1) â‰¤ 0 := by linarith
      rw [abs_of_nonpos h']; ring
    have e4 : |x - 1 - (M+1)| = M + 2 - x := by
      have h' : x - 1 - (M+1) â‰¤ 0 := by linarith
      rw [abs_of_nonpos h']; ring
    linarith
  have hup : âˆ€ i j : Fin (m+2), j < i â†’ (L * A * R) i j = 0 := by
    intro i j hij
    have hv : (j:â„•) < (i:â„•) := hij
    have hjv2 : (j:â„•) â‰  m+1 := by have := i.isLt; omega
    have hjl : Â¬ (j = Fin.last (m+1)) := fun h => hjv2 ((hlast j).mp h)
    have hi0 : Â¬ ((i:â„•) = 0) := by omega
    have h1 : ((j:â„•):â„) + 1 â‰¤ ((i:â„•):â„) := by
      have : (j:â„•) + 1 â‰¤ (i:â„•) := by omega
      exact_mod_cast this
    have h2 : ((i:â„•):â„) â‰¤ (m:â„) + 1 := by
      have : (i:â„•) â‰¤ m + 1 := by have := i.isLt; omega
      exact_mod_cast this
    rw [hCR (L * A) i j, if_neg hjl, hC i j, hCl i]
    simp only [if_neg hi0]
    linarith [key1 ((i:â„•):â„) ((j:â„•):â„) (m:â„) h1 h2]
  have hdiag : âˆ€ i : Fin (m+2), (L * A * R) i i = g (i:â„•) := by
    intro i
    have hiv := i.isLt
    rw [hCR (L * A) i i, hC i i, hg]
    by_cases h0 : (i:â„•) = 0
    Â· have hil : Â¬ (i = Fin.last (m+1)) := fun h => by
        have := (hlast i).mp h
        omega
      have hx : ((i:â„•):â„) = 0 := by rw [h0, Nat.cast_zero]
      rw [if_neg hil, hCl i]
      simp only [if_pos h0, hx]
      have a1 : |(0:â„) - 0| = 0 := by simp
      have a2 : |(0:â„) - ((m:â„)+1)| = (m:â„)+1 := by
        rw [zero_sub, abs_neg]
        exact abs_of_nonneg (by positivity)
      linarith
    Â· by_cases hl : (i:â„•) = m+1
      Â· have hil : i = Fin.last (m+1) := (hlast i).mpr hl
        rw [if_pos hil]
        simp only [if_neg h0, if_pos hl]
        have e1 : |((i:â„•):â„) - ((i:â„•):â„)| = 0 := by simp
        have e2 : |((i:â„•):â„) - 1 - ((i:â„•):â„)| = 1 := by
          have : ((i:â„•):â„) - 1 - ((i:â„•):â„) = -1 := by ring
          rw [this, abs_neg, abs_one]
        linarith
      Â· have hil : Â¬ (i = Fin.last (m+1)) := fun h => hl ((hlast i).mp h)
        rw [if_neg hil, hCl i]
        simp only [if_neg h0, if_neg hl]
        have hlt : (i:â„•) + 1 â‰¤ m + 1 := by omega
        have h3 : ((i:â„•):â„) + 1 â‰¤ (m:â„) + 1 := by exact_mod_cast hlt
        linarith [k3 ((i:â„•):â„) (m:â„) h3]
  have hprod : âˆ i : Fin (m+2), g (i:â„•) = (-1 : â„) ^ (m + 1) * ((m : â„) + 1) * (2 : â„) ^ m := by
    rw [Fin.prod_univ_eq_prod_range g (m+2), Finset.prod_range_succ, Finset.prod_range_succ']
    have hmid : âˆ k âˆˆ Finset.range m, g (k+1) = (-2:â„)^m := by
      have this : âˆ€ k âˆˆ Finset.range m, g (k+1) = -2 := by
        intro k hk
        have hk' : k < m := Finset.mem_range.mp hk
        have h1 : Â¬ (k + 1 = 0) := by omega
        have h2 : Â¬ (k + 1 = m + 1) := by omega
        rw [hg, if_neg h1, if_neg h2]
      rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_range]
    have g0 : g 0 = (m:â„) + 1 := by simp [hg]
    have gl : g (m+1) = -1 := by simp [hg]
    have hneg2 : (-2:â„)^m = (-1)^m * 2^m := by
      rw [â† mul_pow]; norm_num
    rw [hmid, g0, gl, hneg2, pow_succ]
    ring
  have hdet : (L * A * R).det = A.det := by
    rw [Matrix.det_mul, Matrix.det_mul, hLdet, hRdet, one_mul, mul_one]
  calc A.det = (L * A * R).det := hdet.symm
    _ = âˆ i, (L * A * R) i i := hupp _ hup
    _ = âˆ i : Fin (m+2), g (i:â„•) := Finset.prod_congr rfl (fun i _ => hdiag i)
    _ = (-1 : â„) ^ (m + 1) * ((m : â„) + 1) * (2 : â„) ^ m := hprod
lemma rhs_cast (m : â„•) :
    (-1 : â„) ^ (((m + 2 : â„•) : â„¤) - 1) * ((((m + 2 : â„•) : â„¤) : â„) - 1)
        * (2 : â„) ^ (((m + 2 : â„•) : â„¤) - 2)
      = (-1 : â„) ^ (m + 1) * ((m : â„) + 1) * (2 : â„) ^ m := by
  have h1 : (((m + 2 : â„•) : â„¤) - 1) = ((m + 1 : â„•) : â„¤) := by omega
  have h2 : (((m + 2 : â„•) : â„¤) - 2) = (m : â„¤) := by omega
  rw [h1, h2, zpow_natCast, zpow_natCast]
  push_cast
  ring

theorem putnam_1969_a2
    (D : (n : â„•) â†’ Matrix (Fin n) (Fin n) â„)
    (hD : D = fun (n : â„•) => Î» (i : Fin n) (j : Fin n) => |(i : â„) - (j : â„)| )
    : âˆ€ n, n â‰¥ 2 â†’ (D n).det = (-1)^((n : â„¤)-1) * ((n : â„¤)-1) * 2^((n : â„¤)-2) := by
  intro n hn
  obtain âŸ¨m, rflâŸ© : âˆƒ m, n = m + 2 := âŸ¨n - 2, by omegaâŸ©
  subst hD
  exact (abs_diff_matrix_det m).trans (rhs_cast m).symm

#print axioms putnam_1969_a2
