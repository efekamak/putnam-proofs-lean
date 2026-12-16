import Mathlib

open Filter Topology Set

/--
Let $n$ be a positive integer. Prove that $\sum_{k=1}^n(-1)^{\lfloor k(\sqrt{2}-1) \rfloor} \geq 0$.
-/
noncomputable def psum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, ((-1) ^ Int.floor (k * (Real.sqrt 2 - 1)) : ℝ)

noncomputable def blk (j : ℕ) : ℕ := ⌊(j : ℝ) * (1 + Real.sqrt 2)⌋₊

lemma psum_zero : psum 0 = 0 := by
  simp [psum]

lemma blk_ge (J : ℕ) : 2 * J ≤ blk J := by
  unfold blk
  apply Nat.le_floor
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h2 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

lemma exists_block (n : ℕ) : ∃ J, blk J ≤ n ∧ n ≤ blk (J + 1) := by
  classical
  have hex : ∃ m, n < blk m := ⟨n + 1, by have := blk_ge (n + 1); omega⟩
  have h0 : blk 0 = 0 := by simp [blk]
  have hspec := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro h
    rw [h, h0] at hspec
    omega
  obtain ⟨J, hJ⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hmin := Nat.find_min hex (show J < Nat.find hex by omega)
  rw [hJ] at hspec
  exact ⟨J, by omega, le_of_lt hspec⟩

lemma psum_within_block (J n : ℕ) (h1 : blk J ≤ n) (h2 : n ≤ blk (J + 1)) :
    psum n = psum (blk J) + (-1 : ℝ) ^ J * ((n : ℝ) - blk J) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  have hone : (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = 1 := by nlinarith
  have key : ∀ k : ℕ, blk J < k → k ≤ blk (J+1) →
      Int.floor ((k:ℝ) * (Real.sqrt 2 - 1)) = (J : ℤ) := by
    intro k hk1 hk2
    have a1 : (J : ℝ) * (1 + Real.sqrt 2) < k :=
      Nat.lt_of_floor_lt (show ⌊(J : ℝ) * (1 + Real.sqrt 2)⌋₊ < k from hk1)
    have a2 : (k : ℝ) ≤ ((J+1 : ℕ) : ℝ) * (1 + Real.sqrt 2) := by
      have h0 : 0 ≤ ((J+1 : ℕ) : ℝ) * (1 + Real.sqrt 2) := by positivity
      exact (Nat.le_floor_iff h0).1 hk2
    push_cast at a2
    have hkpos : 0 < k := by omega
    have a3 : (k : ℝ) * (Real.sqrt 2 - 1) ≠ (J : ℝ) + 1 := by
      intro h
      apply irrational_sqrt_two.ne_rat (((k + J + 1 : ℕ) : ℚ) / k)
      have : (k : ℝ) ≠ 0 := by positivity
      push_cast
      rw [eq_div_iff this]
      linarith
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · have := mul_lt_mul_of_pos_right a1 (show 0 < Real.sqrt 2 - 1 by linarith)
      have e : (J : ℝ) * (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = J := by
        rw [mul_assoc, hone, mul_one]
      linarith
    · have := mul_le_mul_of_nonneg_right a2 (show 0 ≤ Real.sqrt 2 - 1 by linarith)
      have e : ((J : ℝ)+1) * (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = J + 1 := by
        rw [mul_assoc, hone, mul_one]
      exact lt_of_le_of_ne (by linarith) a3
  revert h2
  induction n, h1 using Nat.le_induction with
  | base => intro _; simp
  | succ m hm ih =>
    intro h2
    have ih' := ih (by omega)
    have hstep : psum (m+1) = psum m
        + ((-1) ^ Int.floor (((m+1 : ℕ) : ℝ) * (Real.sqrt 2 - 1)) : ℝ) := by
      unfold psum
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hstep, key (m+1) (by omega) h2, ih', zpow_natCast]
    push_cast
    ring

lemma psum_at_block (J : ℕ) :
    psum (blk J) = (if Even J then (0 : ℝ) else 2)
      + psum ((Finset.Icc 1 J).filter (fun m => blk m < J)).card := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  have hs3 : Real.sqrt 2 < 2 := by nlinarith
  have ha0 : 0 < Real.sqrt 2 - 1 := by linarith
  have ha1 : Real.sqrt 2 - 1 < 1 := by linarith
  have hinv : (Real.sqrt 2 - 1) * (1 + Real.sqrt 2) = 1 := by nlinarith
  have hnn : ∀ j : ℕ, 0 ≤ (j : ℝ) * (Real.sqrt 2 - 1) := fun j =>
    mul_nonneg (Nat.cast_nonneg _) ha0.le
  have hirr : ∀ m n : ℕ, 1 ≤ m → (m : ℝ) * (1 + Real.sqrt 2) ≠ n := by
    intro m n hm h
    have hm0 : (m : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    apply irrational_sqrt_two
    refine ⟨((n : ℚ) - m) / m, ?_⟩
    push_cast
    rw [div_eq_iff hm0]
    linear_combination (-1 : ℝ) * h
  let f : ℕ → ℕ := fun j => ⌊(j : ℝ) * (Real.sqrt 2 - 1)⌋₊
  have hf : ∀ j : ℕ, f j = ⌊(j : ℝ) * (Real.sqrt 2 - 1)⌋₊ := fun j => rfl
  have hblk : ∀ j : ℕ, blk j = 2 * j + f j := by
    intro j
    have e : (j : ℝ) * (1 + Real.sqrt 2)
        = (j : ℝ) * (Real.sqrt 2 - 1) + ((2 * j : ℕ) : ℝ) := by
      push_cast; ring
    unfold blk
    rw [e, Nat.floor_add_natCast (hnn j), hf]
    omega
  have hcard : ∀ J : ℕ, ((Finset.Icc 1 J).filter (fun m => blk m < J)).card = f J := by
    intro J
    have : (Finset.Icc 1 J).filter (fun m => blk m < J) = Finset.Icc 1 (f J) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hpos : 0 ≤ (k : ℝ) * (1 + Real.sqrt 2) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith)
      have hlt : blk k < J ↔ (k : ℝ) * (1 + Real.sqrt 2) < J := Nat.floor_lt hpos
      have hle : k ≤ f J ↔ (k : ℝ) ≤ (J : ℝ) * (Real.sqrt 2 - 1) :=
        Nat.le_floor_iff (hnn J)
      have e : (k : ℝ) * (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = k := by
        linear_combination (k : ℝ) * hinv
      have e2 : (J : ℝ) * (Real.sqrt 2 - 1) * (1 + Real.sqrt 2) = J := by
        linear_combination (J : ℝ) * hinv
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        refine ⟨h1, hle.2 ?_⟩
        have := mul_lt_mul_of_pos_right (hlt.1 h3) ha0
        linarith
      · rintro ⟨h1, h2⟩
        have hne : (k : ℝ) ≠ (J : ℝ) * (Real.sqrt 2 - 1) := by
          intro h
          apply hirr k J h1
          rw [h, e2]
        have := mul_lt_mul_of_pos_right (lt_of_le_of_ne (hle.1 h2) hne)
          (show 0 < 1 + Real.sqrt 2 by linarith)
        have h3 : blk k < J := hlt.2 (by linarith)
        have := blk_ge k
        exact ⟨⟨h1, by omega⟩, h3⟩
    rw [this, Nat.card_Icc]
    omega
  have hps : ∀ a : ℕ, psum (a + 1) = psum a + (-1 : ℝ) ^ (f (a + 1)) := by
    intro a
    have hfl : Int.floor (((a + 1 : ℕ) : ℝ) * (Real.sqrt 2 - 1)) = ((f (a + 1) : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff, hf]
      constructor
      · exact_mod_cast Nat.floor_le (hnn (a + 1))
      · exact_mod_cast Nat.lt_floor_add_one (((a + 1 : ℕ) : ℝ) * (Real.sqrt 2 - 1))
    unfold psum
    rw [Finset.sum_Icc_succ_top (by omega), hfl, zpow_natCast]
  have hstep : ∀ J : ℕ, psum (f (J + 1))
      = psum (f J) + (-1 : ℝ) ^ J * ((f (J + 1) : ℝ) - f J) := by
    intro J
    have hcast : ((J + 1 : ℕ) : ℝ) * (Real.sqrt 2 - 1)
        = (J : ℝ) * (Real.sqrt 2 - 1) + (Real.sqrt 2 - 1) := by
      push_cast; ring
    have h1 : f J ≤ f (J + 1) := by
      rw [hf, hf]
      apply Nat.floor_le_floor
      rw [hcast]; linarith
    have h2 : f (J + 1) ≤ f J + 1 := by
      rw [hf, hf, ← Nat.floor_add_one (hnn J)]
      apply Nat.floor_le_floor
      rw [hcast]; linarith
    rcases Nat.lt_or_ge (f J) (f (J + 1)) with h | h
    · have hm : f (J + 1) = f J + 1 := by omega
      have hA : ((f (J + 1) : ℕ) : ℝ) ≤ ((J + 1 : ℕ) : ℝ) * (Real.sqrt 2 - 1) :=
        Nat.floor_le (hnn (J + 1))
      have hB : (J : ℝ) * (Real.sqrt 2 - 1) < (f J : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      rw [hm] at hA
      push_cast at hA
      have hB' := mul_lt_mul_of_pos_right hB (show 0 < 1 + Real.sqrt 2 by linarith)
      have hA' := mul_le_mul_of_nonneg_right hA (show 0 ≤ 1 + Real.sqrt 2 by linarith)
      have e1 : (J : ℝ) * (Real.sqrt 2 - 1) * (1 + Real.sqrt 2) = J := by
        linear_combination (J : ℝ) * hinv
      have e2 : ((J : ℝ) + 1) * (Real.sqrt 2 - 1) * (1 + Real.sqrt 2) = J + 1 := by
        linear_combination ((J : ℝ) + 1) * hinv
      have hne := hirr (f J + 1) (J + 1) (by omega)
      push_cast at hne
      have hC : ((f J : ℝ) + 1) * (1 + Real.sqrt 2) < (J : ℝ) + 1 :=
        lt_of_le_of_ne (by linarith) hne
      have hb : blk (f J + 1) = J := by
        unfold blk
        rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) (by linarith))]
        push_cast
        exact ⟨by linarith, hC⟩
      have hpar : (-1 : ℝ) ^ (f (f J + 1)) = (-1 : ℝ) ^ J := by
        have := hblk (f J + 1)
        rw [hb] at this
        conv_rhs => rw [this, pow_add, pow_mul]
        simp
      rw [hm, hps, hpar]
      push_cast
      ring
    · have hm : f (J + 1) = f J := by omega
      rw [hm]; ring
  have main : ∀ J : ℕ, psum (blk J) = (if Even J then (0 : ℝ) else 2) + psum (f J) := by
    intro J
    induction J with
    | zero =>
      have h0 : f 0 = 0 := by simp [hf]
      have hb0 : blk 0 = 0 := by rw [hblk, h0]
      simp [hb0, h0, psum_zero]
    | succ J ih =>
      have hmono : blk J ≤ blk (J + 1) := by
        have : f J ≤ f (J + 1) := by
          rw [hf, hf]
          apply Nat.floor_le_floor
          push_cast; nlinarith
        rw [hblk, hblk]; omega
      have hw := psum_within_block J (blk (J + 1)) hmono le_rfl
      have hif : (if Even (J + 1) then (0 : ℝ) else 2)
          = (if Even J then (0 : ℝ) else 2) + 2 * (-1 : ℝ) ^ J := by
        rcases Nat.even_or_odd J with h | h
        · simp [Nat.even_add_one, h, h.neg_one_pow]
        · simp [Nat.even_add_one, Nat.not_even_iff_odd.2 h, h.neg_one_pow]
      rw [hw, ih, hif, hstep J, hblk (J + 1), hblk J]
      push_cast
      ring
  rw [hcard]
  exact main J

lemma card_bound (J : ℕ) :
    2 * ((Finset.Icc 1 J).filter (fun m => blk m < J)).card ≤ J := by
  have h : (Finset.Icc 1 J).filter (fun m => blk m < J) ⊆ Finset.Icc 1 (J / 2) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    have := blk_ge m
    omega
  have hc := Finset.card_le_card h
  rw [Nat.card_Icc] at hc
  omega

theorem putnam_2020_b6
    (n : ℕ)
    (npos : n > 0)
    : ∑ k ∈ Finset.Icc 1 n, ((-1) ^ Int.floor (k * (Real.sqrt 2 - 1)) : ℝ) ≥ 0 := by
  have key : ∀ n : ℕ, 0 ≤ psum n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        exact le_of_eq psum_zero.symm
      have aux : ∀ J', J' ≤ n / 2 + 1 →
          0 ≤ psum ((Finset.Icc 1 J').filter (fun m => blk m < J')).card := by
        intro J' hJ'
        have hb := card_bound J'
        apply ih
        omega
      have aux2 : ∀ J', J' ≤ n / 2 + 1 → 0 ≤ psum (blk J') := by
        intro J' hJ'
        rw [psum_at_block J']
        have := aux J' hJ'
        split_ifs <;> linarith
      obtain ⟨J, hJ1, hJ2⟩ := exists_block n
      have hJn : 2 * J ≤ n := le_trans (blk_ge J) hJ1
      rcases Nat.even_or_odd J with he | ho
      · have h1 := psum_within_block J n hJ1 hJ2
        rw [he.neg_one_pow, one_mul] at h1
        have hcn : (blk J : ℝ) ≤ n := by exact_mod_cast hJ1
        have := aux2 J (by omega)
        linarith
      · have h1 := psum_within_block J n hJ1 hJ2
        have h2 := psum_within_block J (blk (J + 1)) (le_trans hJ1 hJ2) le_rfl
        rw [ho.neg_one_pow] at h1 h2
        have hcn : (n : ℝ) ≤ blk (J + 1) := by exact_mod_cast hJ2
        have := aux2 (J + 1) (by omega)
        linarith
  show 0 ≤ psum n
  exact key n

#print axioms putnam_2020_b6
