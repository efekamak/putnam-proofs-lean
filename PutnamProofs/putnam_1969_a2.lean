import Mathlib

open Matrix Filter Topology Set Nat

/--
Let $D_n$ be the determinant of the $n$ by $n$ matrix whose value in the $i$th row and $j$th column is $|i-j|$. Show that $D_n = (-1)^{n-1} * (n-1) * (2^{n-2}).$
-/
-- Core fact: the determinant of the `(m+2) × (m+2)` matrix `|i - j|`.
lemma abs_diff_matrix_det (m : ℕ) :
    (Matrix.of (fun (i j : Fin (m + 2)) => |(i : ℝ) - (j : ℝ)|)).det
      = (-1 : ℝ) ^ (m + 1) * ((m : ℝ) + 1) * (2 : ℝ) ^ m := by
  suffices key : ∀ A : Matrix (Fin (m+2)) (Fin (m+2)) ℝ,
      (∀ i j, A i j = |((i:ℕ):ℝ) - ((j:ℕ):ℝ)|) →
      A.det = (-1 : ℝ) ^ (m + 1) * ((m : ℝ) + 1) * (2 : ℝ) ^ m by
    exact key _ (fun i j => rfl)
  intro A hA
  have hlast : ∀ i : Fin (m+2), i = Fin.last (m+1) ↔ (i:ℕ) = m+1 := by
    intro i
    constructor
    · intro h
      simp [h]
    · intro h
      apply Fin.ext
      simp [h]
  have hlow : ∀ M : Matrix (Fin (m+2)) (Fin (m+2)) ℝ, (∀ i j : Fin (m+2), i < j → M i j = 0) →
      M.det = ∏ i, M i i := by
    intro M h
    first
      | exact Matrix.det_of_lowerTriangular M (fun i j hij => h i j hij)
      | exact Matrix.det_of_lowerTriangular (fun i j hij => h i j hij)
      | exact Matrix.det_of_lowerTriangular M (fun i j hij => h i j (OrderDual.toDual_lt_toDual.mp hij))
  have hupp : ∀ M : Matrix (Fin (m+2)) (Fin (m+2)) ℝ, (∀ i j : Fin (m+2), j < i → M i j = 0) →
      M.det = ∏ i, M i i := by
    intro M h
    first
      | exact Matrix.det_of_upperTriangular (fun i j hij => h i j hij)
      | exact Matrix.det_of_upperTriangular M (fun i j hij => h i j hij)
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ n, g n = if n = 0 then (m:ℝ) + 1 else if n = m + 1 then -1 else -2 :=
    ⟨fun n => if n = 0 then (m:ℝ) + 1 else if n = m + 1 then -1 else -2, fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Matrix (Fin (m+2)) (Fin (m+2)) ℝ, ∀ i k,
      L i k = (if k = i then 1 else 0) - (if (k:ℕ) + 1 = (i:ℕ) then 1 else 0) :=
    ⟨Matrix.of fun i k => (if k = i then 1 else 0) - (if (k:ℕ) + 1 = (i:ℕ) then 1 else 0),
      fun _ _ => rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Matrix (Fin (m+2)) (Fin (m+2)) ℝ, ∀ k j,
      R k j = (if k = j then 1 else 0) +
        (if k = Fin.last (m+1) ∧ j ≠ Fin.last (m+1) then 1 else 0) :=
    ⟨Matrix.of fun k j => (if k = j then 1 else 0) +
        (if k = Fin.last (m+1) ∧ j ≠ Fin.last (m+1) then 1 else 0), fun _ _ => rfl⟩
  have hLlow : ∀ i j : Fin (m+2), i < j → L i j = 0 := by
    intro i j hij
    have hv : (i:ℕ) < (j:ℕ) := hij
    have h1 : ¬ (j = i) := hij.ne'
    have h2 : ¬ ((j:ℕ) + 1 = (i:ℕ)) := by omega
    rw [hL, if_neg h1, if_neg h2, sub_zero]
  have hLdet : L.det = 1 := by
    rw [hlow L hLlow]
    apply Finset.prod_eq_one
    intro i _
    have h1 : i = i := rfl
    have h2 : ¬ ((i:ℕ) + 1 = (i:ℕ)) := by omega
    rw [hL, if_pos h1, if_neg h2, sub_zero]
  have hRlow : ∀ i j : Fin (m+2), i < j → R i j = 0 := by
    intro i j hij
    have hv : (i:ℕ) < (j:ℕ) := hij
    have h1 : ¬ (i = j) := hij.ne
    have h2 : ¬ (i = Fin.last (m+1) ∧ j ≠ Fin.last (m+1)) := by
      rintro ⟨h, _⟩
      have h3 := (hlast i).mp h
      have h4 := j.isLt
      omega
    rw [hR, if_neg h1, if_neg h2, add_zero]
  have hRdet : R.det = 1 := by
    rw [hlow R hRlow]
    apply Finset.prod_eq_one
    intro i _
    have h1 : i = i := rfl
    have h2 : ¬ (i = Fin.last (m+1) ∧ i ≠ Fin.last (m+1)) := fun h => h.2 h.1
    rw [hR, if_pos h1, if_neg h2, add_zero]
  have hCR : ∀ (C : Matrix (Fin (m+2)) (Fin (m+2)) ℝ) (i j : Fin (m+2)),
      (C * R) i j = C i j + (if j = Fin.last (m+1) then 0 else C i (Fin.last (m+1))) := by
    intro C i j
    simp only [Matrix.mul_apply, hR, mul_add, Finset.sum_add_distrib]
    by_cases hj : j = Fin.last (m+1)
    · simp [hj]
    · simp [hj]
  have hC : ∀ i j : Fin (m+2), (L * A) i j = |((i:ℕ):ℝ) - ((j:ℕ):ℝ)| -
      (if (i:ℕ) = 0 then 0 else |((i:ℕ):ℝ) - 1 - ((j:ℕ):ℝ)|) := by
    intro i j
    have e : (L * A) i j = ∑ k : Fin (m+2), ((if k = i then (1:ℝ) else 0) -
        (if (k:ℕ)+1 = (i:ℕ) then (1:ℝ) else 0)) * |((k:ℕ):ℝ) - ((j:ℕ):ℝ)| := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [hL, hA]
    have h1 : ∑ k : Fin (m+2), (if k = i then (1:ℝ) else 0) * |((k:ℕ):ℝ) - ((j:ℕ):ℝ)|
        = |((i:ℕ):ℝ) - ((j:ℕ):ℝ)| := by simp
    have h2 : ∑ k : Fin (m+2), (if (k:ℕ)+1 = (i:ℕ) then (1:ℝ) else 0) * |((k:ℕ):ℝ) - ((j:ℕ):ℝ)|
        = (if (i:ℕ) = 0 then 0 else |((i:ℕ):ℝ) - 1 - ((j:ℕ):ℝ)|) := by
      by_cases hi : (i:ℕ) = 0
      · rw [if_pos hi]
        apply Finset.sum_eq_zero
        intro k _
        have hn : ¬ ((k:ℕ)+1 = (i:ℕ)) := by omega
        rw [if_neg hn, zero_mul]
      · rw [if_neg hi]
        obtain ⟨t, ht⟩ : ∃ t, (i:ℕ) = t + 1 := ⟨(i:ℕ) - 1, by omega⟩
        have htl : t < m + 2 := by have := i.isLt; omega
        have e2 : ((i:ℕ):ℝ) = (t:ℝ) + 1 := by rw [ht, Nat.cast_add, Nat.cast_one]
        have h4 : ∀ k : Fin (m+2), (if (k:ℕ)+1 = (i:ℕ) then (1:ℝ) else 0) * |((k:ℕ):ℝ) - ((j:ℕ):ℝ)|
            = if k = ⟨t, htl⟩ then |(t:ℝ) - ((j:ℕ):ℝ)| else 0 := by
          intro k
          by_cases hk : k = ⟨t, htl⟩
          · have hk' : (k:ℕ) = t := congrArg Fin.val hk
            have hk2 : (k:ℕ) + 1 = (i:ℕ) := by omega
            rw [if_pos hk2, if_pos hk, one_mul, hk']
          · have hn : ¬ ((k:ℕ) + 1 = (i:ℕ)) := by
              intro h
              apply hk
              apply Fin.ext
              show (k:ℕ) = t
              omega
            rw [if_neg hn, if_neg hk, zero_mul]
        rw [Finset.sum_congr rfl (fun k _ => h4 k), Finset.sum_ite_eq']
        rw [if_pos (Finset.mem_univ (⟨t, htl⟩ : Fin (m+2))), e2]
        congr 1
        ring
    rw [e]
    simp only [_root_.sub_mul, Finset.sum_sub_distrib]
    linarith [h1, h2]
  have hCl : ∀ i : Fin (m+2), (L * A) i (Fin.last (m+1)) = |((i:ℕ):ℝ) - ((m:ℝ)+1)| -
      (if (i:ℕ) = 0 then 0 else |((i:ℕ):ℝ) - 1 - ((m:ℝ)+1)|) := by
    intro i
    have h := hC i (Fin.last (m+1))
    rw [Fin.val_last] at h
    push_cast at h
    exact h
  have key1 : ∀ x y M : ℝ, y + 1 ≤ x → x ≤ M + 1 →
      |x - y| - |x - 1 - y| + (|x - (M+1)| - |x - 1 - (M+1)|) = 0 := by
    intro x y M h1 h2
    have e1 : |x - y| = x - y := abs_of_nonneg (by linarith)
    have e2 : |x - 1 - y| = x - 1 - y := abs_of_nonneg (by linarith)
    have e3 : |x - (M+1)| = M + 1 - x := by
      have h' : x - (M+1) ≤ 0 := by linarith
      rw [abs_of_nonpos h']; ring
    have e4 : |x - 1 - (M+1)| = M + 2 - x := by
      have h' : x - 1 - (M+1) ≤ 0 := by linarith
      rw [abs_of_nonpos h']; ring
    linarith
  have k3 : ∀ x M : ℝ, x + 1 ≤ M + 1 →
      |x - x| - |x - 1 - x| + (|x - (M+1)| - |x - 1 - (M+1)|) = -2 := by
    intro x M h
    have e1 : |x - x| = 0 := by simp
    have e2 : |x - 1 - x| = 1 := by
      have : x - 1 - x = -1 := by ring
      rw [this, abs_neg, abs_one]
    have e3 : |x - (M+1)| = M + 1 - x := by
      have h' : x - (M+1) ≤ 0 := by linarith
      rw [abs_of_nonpos h']; ring
    have e4 : |x - 1 - (M+1)| = M + 2 - x := by
      have h' : x - 1 - (M+1) ≤ 0 := by linarith
      rw [abs_of_nonpos h']; ring
    linarith
  have hup : ∀ i j : Fin (m+2), j < i → (L * A * R) i j = 0 := by
    intro i j hij
    have hv : (j:ℕ) < (i:ℕ) := hij
    have hjv2 : (j:ℕ) ≠ m+1 := by have := i.isLt; omega
    have hjl : ¬ (j = Fin.last (m+1)) := fun h => hjv2 ((hlast j).mp h)
    have hi0 : ¬ ((i:ℕ) = 0) := by omega
    have h1 : ((j:ℕ):ℝ) + 1 ≤ ((i:ℕ):ℝ) := by
      have : (j:ℕ) + 1 ≤ (i:ℕ) := by omega
      exact_mod_cast this
    have h2 : ((i:ℕ):ℝ) ≤ (m:ℝ) + 1 := by
      have : (i:ℕ) ≤ m + 1 := by have := i.isLt; omega
      exact_mod_cast this
    rw [hCR (L * A) i j, if_neg hjl, hC i j, hCl i]
    simp only [if_neg hi0]
    linarith [key1 ((i:ℕ):ℝ) ((j:ℕ):ℝ) (m:ℝ) h1 h2]
  have hdiag : ∀ i : Fin (m+2), (L * A * R) i i = g (i:ℕ) := by
    intro i
    have hiv := i.isLt
    rw [hCR (L * A) i i, hC i i, hg]
    by_cases h0 : (i:ℕ) = 0
    · have hil : ¬ (i = Fin.last (m+1)) := fun h => by
        have := (hlast i).mp h
        omega
      have hx : ((i:ℕ):ℝ) = 0 := by rw [h0, Nat.cast_zero]
      rw [if_neg hil, hCl i]
      simp only [if_pos h0, hx]
      have a1 : |(0:ℝ) - 0| = 0 := by simp
      have a2 : |(0:ℝ) - ((m:ℝ)+1)| = (m:ℝ)+1 := by
        rw [zero_sub, abs_neg]
        exact abs_of_nonneg (by positivity)
      linarith
    · by_cases hl : (i:ℕ) = m+1
      · have hil : i = Fin.last (m+1) := (hlast i).mpr hl
        rw [if_pos hil]
        simp only [if_neg h0, if_pos hl]
        have e1 : |((i:ℕ):ℝ) - ((i:ℕ):ℝ)| = 0 := by simp
        have e2 : |((i:ℕ):ℝ) - 1 - ((i:ℕ):ℝ)| = 1 := by
          have : ((i:ℕ):ℝ) - 1 - ((i:ℕ):ℝ) = -1 := by ring
          rw [this, abs_neg, abs_one]
        linarith
      · have hil : ¬ (i = Fin.last (m+1)) := fun h => hl ((hlast i).mp h)
        rw [if_neg hil, hCl i]
        simp only [if_neg h0, if_neg hl]
        have hlt : (i:ℕ) + 1 ≤ m + 1 := by omega
        have h3 : ((i:ℕ):ℝ) + 1 ≤ (m:ℝ) + 1 := by exact_mod_cast hlt
        linarith [k3 ((i:ℕ):ℝ) (m:ℝ) h3]
  have hprod : ∏ i : Fin (m+2), g (i:ℕ) = (-1 : ℝ) ^ (m + 1) * ((m : ℝ) + 1) * (2 : ℝ) ^ m := by
    rw [Fin.prod_univ_eq_prod_range g (m+2), Finset.prod_range_succ, Finset.prod_range_succ']
    have hmid : ∏ k ∈ Finset.range m, g (k+1) = (-2:ℝ)^m := by
      have this : ∀ k ∈ Finset.range m, g (k+1) = -2 := by
        intro k hk
        have hk' : k < m := Finset.mem_range.mp hk
        have h1 : ¬ (k + 1 = 0) := by omega
        have h2 : ¬ (k + 1 = m + 1) := by omega
        rw [hg, if_neg h1, if_neg h2]
      rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_range]
    have g0 : g 0 = (m:ℝ) + 1 := by simp [hg]
    have gl : g (m+1) = -1 := by simp [hg]
    have hneg2 : (-2:ℝ)^m = (-1)^m * 2^m := by
      rw [← mul_pow]; norm_num
    rw [hmid, g0, gl, hneg2, pow_succ]
    ring
  have hdet : (L * A * R).det = A.det := by
    rw [Matrix.det_mul, Matrix.det_mul, hLdet, hRdet, one_mul, mul_one]
  calc A.det = (L * A * R).det := hdet.symm
    _ = ∏ i, (L * A * R) i i := hupp _ hup
    _ = ∏ i : Fin (m+2), g (i:ℕ) := Finset.prod_congr rfl (fun i _ => hdiag i)
    _ = (-1 : ℝ) ^ (m + 1) * ((m : ℝ) + 1) * (2 : ℝ) ^ m := hprod
lemma rhs_cast (m : ℕ) :
    (-1 : ℝ) ^ (((m + 2 : ℕ) : ℤ) - 1) * ((((m + 2 : ℕ) : ℤ) : ℝ) - 1)
        * (2 : ℝ) ^ (((m + 2 : ℕ) : ℤ) - 2)
      = (-1 : ℝ) ^ (m + 1) * ((m : ℝ) + 1) * (2 : ℝ) ^ m := by
  have h1 : (((m + 2 : ℕ) : ℤ) - 1) = ((m + 1 : ℕ) : ℤ) := by omega
  have h2 : (((m + 2 : ℕ) : ℤ) - 2) = (m : ℤ) := by omega
  rw [h1, h2, zpow_natCast, zpow_natCast]
  push_cast
  ring

theorem putnam_1969_a2
    (D : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ)
    (hD : D = fun (n : ℕ) => λ (i : Fin n) (j : Fin n) => |(i : ℝ) - (j : ℝ)| )
    : ∀ n, n ≥ 2 → (D n).det = (-1)^((n : ℤ)-1) * ((n : ℤ)-1) * 2^((n : ℤ)-2) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  subst hD
  exact (abs_diff_matrix_det m).trans (rhs_cast m).symm

#print axioms putnam_1969_a2
