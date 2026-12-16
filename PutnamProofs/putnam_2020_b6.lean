import Mathlib

open Filter Topology Set

/--
Let $n$ be a positive integer. Prove that $\sum_{k=1}^n(-1)^{\lfloor k(\sqrt{2}-1) \rfloor} \geq 0$.
-/
noncomputable def psum (n : â„•) : â„ :=
  âˆ‘ k âˆˆ Finset.Icc 1 n, ((-1) ^ Int.floor (k * (Real.sqrt 2 - 1)) : â„)

noncomputable def blk (j : â„•) : â„• := âŒŠ(j : â„) * (1 + Real.sqrt 2)âŒ‹â‚Š

lemma psum_zero : psum 0 = 0 := by
  simp [psum]

lemma blk_ge (J : â„•) : 2 * J â‰¤ blk J := by
  unfold blk
  apply Nat.le_floor
  have h1 : (1 : â„) â‰¤ Real.sqrt 2 := by
    rw [show (1 : â„) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h2 : (0 : â„) â‰¤ (J : â„) := Nat.cast_nonneg J
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

lemma exists_block (n : â„•) : âˆƒ J, blk J â‰¤ n âˆ§ n â‰¤ blk (J + 1) := by
  classical
  have hex : âˆƒ m, n < blk m := âŸ¨n + 1, by have := blk_ge (n + 1); omegaâŸ©
  have h0 : blk 0 = 0 := by simp [blk]
  have hspec := Nat.find_spec hex
  have hne : Nat.find hex â‰  0 := by
    intro h
    rw [h, h0] at hspec
    omega
  obtain âŸ¨J, hJâŸ© := Nat.exists_eq_succ_of_ne_zero hne
  have hmin := Nat.find_min hex (show J < Nat.find hex by omega)
  rw [hJ] at hspec
  exact âŸ¨J, by omega, le_of_lt hspecâŸ©

lemma psum_within_block (J n : â„•) (h1 : blk J â‰¤ n) (h2 : n â‰¤ blk (J + 1)) :
    psum n = psum (blk J) + (-1 : â„) ^ J * ((n : â„) - blk J) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 â‰¤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  have hone : (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = 1 := by nlinarith
  have key : âˆ€ k : â„•, blk J < k â†’ k â‰¤ blk (J+1) â†’
      Int.floor ((k:â„) * (Real.sqrt 2 - 1)) = (J : â„¤) := by
    intro k hk1 hk2
    have a1 : (J : â„) * (1 + Real.sqrt 2) < k :=
      Nat.lt_of_floor_lt (show âŒŠ(J : â„) * (1 + Real.sqrt 2)âŒ‹â‚Š < k from hk1)
    have a2 : (k : â„) â‰¤ ((J+1 : â„•) : â„) * (1 + Real.sqrt 2) := by
      have h0 : 0 â‰¤ ((J+1 : â„•) : â„) * (1 + Real.sqrt 2) := by positivity
      exact (Nat.le_floor_iff h0).1 hk2
    push_cast at a2
    have hkpos : 0 < k := by omega
    have a3 : (k : â„) * (Real.sqrt 2 - 1) â‰  (J : â„) + 1 := by
      intro h
      apply irrational_sqrt_two.ne_rat (((k + J + 1 : â„•) : â„š) / k)
      have : (k : â„) â‰  0 := by positivity
      push_cast
      rw [eq_div_iff this]
      linarith
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    Â· have := mul_lt_mul_of_pos_right a1 (show 0 < Real.sqrt 2 - 1 by linarith)
      have e : (J : â„) * (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = J := by
        rw [mul_assoc, hone, mul_one]
      linarith
    Â· have := mul_le_mul_of_nonneg_right a2 (show 0 â‰¤ Real.sqrt 2 - 1 by linarith)
      have e : ((J : â„)+1) * (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = J + 1 := by
        rw [mul_assoc, hone, mul_one]
      exact lt_of_le_of_ne (by linarith) a3
  revert h2
  induction n, h1 using Nat.le_induction with
  | base => intro _; simp
  | succ m hm ih =>
    intro h2
    have ih' := ih (by omega)
    have hstep : psum (m+1) = psum m
        + ((-1) ^ Int.floor (((m+1 : â„•) : â„) * (Real.sqrt 2 - 1)) : â„) := by
      unfold psum
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hstep, key (m+1) (by omega) h2, ih', zpow_natCast]
    push_cast
    ring

lemma psum_at_block (J : â„•) :
    psum (blk J) = (if Even J then (0 : â„) else 2)
      + psum ((Finset.Icc 1 J).filter (fun m => blk m < J)).card := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 â‰¤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  have hs3 : Real.sqrt 2 < 2 := by nlinarith
  have ha0 : 0 < Real.sqrt 2 - 1 := by linarith
  have ha1 : Real.sqrt 2 - 1 < 1 := by linarith
  have hinv : (Real.sqrt 2 - 1) * (1 + Real.sqrt 2) = 1 := by nlinarith
  have hnn : âˆ€ j : â„•, 0 â‰¤ (j : â„) * (Real.sqrt 2 - 1) := fun j =>
    mul_nonneg (Nat.cast_nonneg _) ha0.le
  have hirr : âˆ€ m n : â„•, 1 â‰¤ m â†’ (m : â„) * (1 + Real.sqrt 2) â‰  n := by
    intro m n hm h
    have hm0 : (m : â„) â‰  0 := by
      have : (1 : â„) â‰¤ m := by exact_mod_cast hm
      linarith
    apply irrational_sqrt_two
    refine âŸ¨((n : â„š) - m) / m, ?_âŸ©
    push_cast
    rw [div_eq_iff hm0]
    linear_combination (-1 : â„) * h
  let f : â„• â†’ â„• := fun j => âŒŠ(j : â„) * (Real.sqrt 2 - 1)âŒ‹â‚Š
  have hf : âˆ€ j : â„•, f j = âŒŠ(j : â„) * (Real.sqrt 2 - 1)âŒ‹â‚Š := fun j => rfl
  have hblk : âˆ€ j : â„•, blk j = 2 * j + f j := by
    intro j
    have e : (j : â„) * (1 + Real.sqrt 2)
        = (j : â„) * (Real.sqrt 2 - 1) + ((2 * j : â„•) : â„) := by
      push_cast; ring
    unfold blk
    rw [e, Nat.floor_add_natCast (hnn j), hf]
    omega
  have hcard : âˆ€ J : â„•, ((Finset.Icc 1 J).filter (fun m => blk m < J)).card = f J := by
    intro J
    have : (Finset.Icc 1 J).filter (fun m => blk m < J) = Finset.Icc 1 (f J) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hpos : 0 â‰¤ (k : â„) * (1 + Real.sqrt 2) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith)
      have hlt : blk k < J â†” (k : â„) * (1 + Real.sqrt 2) < J := Nat.floor_lt hpos
      have hle : k â‰¤ f J â†” (k : â„) â‰¤ (J : â„) * (Real.sqrt 2 - 1) :=
        Nat.le_floor_iff (hnn J)
      have e : (k : â„) * (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = k := by
        linear_combination (k : â„) * hinv
      have e2 : (J : â„) * (Real.sqrt 2 - 1) * (1 + Real.sqrt 2) = J := by
        linear_combination (J : â„) * hinv
      constructor
      Â· rintro âŸ¨âŸ¨h1, _âŸ©, h3âŸ©
        refine âŸ¨h1, hle.2 ?_âŸ©
        have := mul_lt_mul_of_pos_right (hlt.1 h3) ha0
        linarith
      Â· rintro âŸ¨h1, h2âŸ©
        have hne : (k : â„) â‰  (J : â„) * (Real.sqrt 2 - 1) := by
          intro h
          apply hirr k J h1
          rw [h, e2]
        have := mul_lt_mul_of_pos_right (lt_of_le_of_ne (hle.1 h2) hne)
          (show 0 < 1 + Real.sqrt 2 by linarith)
        have h3 : blk k < J := hlt.2 (by linarith)
        have := blk_ge k
        exact âŸ¨âŸ¨h1, by omegaâŸ©, h3âŸ©
    rw [this, Nat.card_Icc]
    omega
  have hps : âˆ€ a : â„•, psum (a + 1) = psum a + (-1 : â„) ^ (f (a + 1)) := by
    intro a
    have hfl : Int.floor (((a + 1 : â„•) : â„) * (Real.sqrt 2 - 1)) = ((f (a + 1) : â„•) : â„¤) := by
      rw [Int.floor_eq_iff, hf]
      constructor
      Â· exact_mod_cast Nat.floor_le (hnn (a + 1))
      Â· exact_mod_cast Nat.lt_floor_add_one (((a + 1 : â„•) : â„) * (Real.sqrt 2 - 1))
    unfold psum
    rw [Finset.sum_Icc_succ_top (by omega), hfl, zpow_natCast]
  have hstep : âˆ€ J : â„•, psum (f (J + 1))
      = psum (f J) + (-1 : â„) ^ J * ((f (J + 1) : â„) - f J) := by
    intro J
    have hcast : ((J + 1 : â„•) : â„) * (Real.sqrt 2 - 1)
        = (J : â„) * (Real.sqrt 2 - 1) + (Real.sqrt 2 - 1) := by
      push_cast; ring
    have h1 : f J â‰¤ f (J + 1) := by
      rw [hf, hf]
      apply Nat.floor_le_floor
      rw [hcast]; linarith
    have h2 : f (J + 1) â‰¤ f J + 1 := by
      rw [hf, hf, â† Nat.floor_add_one (hnn J)]
      apply Nat.floor_le_floor
      rw [hcast]; linarith
    rcases Nat.lt_or_ge (f J) (f (J + 1)) with h | h
    Â· have hm : f (J + 1) = f J + 1 := by omega
      have hA : ((f (J + 1) : â„•) : â„) â‰¤ ((J + 1 : â„•) : â„) * (Real.sqrt 2 - 1) :=
        Nat.floor_le (hnn (J + 1))
      have hB : (J : â„) * (Real.sqrt 2 - 1) < (f J : â„) + 1 :=
        Nat.lt_floor_add_one _
      rw [hm] at hA
      push_cast at hA
      have hB' := mul_lt_mul_of_pos_right hB (show 0 < 1 + Real.sqrt 2 by linarith)
      have hA' := mul_le_mul_of_nonneg_right hA (show 0 â‰¤ 1 + Real.sqrt 2 by linarith)
      have e1 : (J : â„) * (Real.sqrt 2 - 1) * (1 + Real.sqrt 2) = J := by
        linear_combination (J : â„) * hinv
      have e2 : ((J : â„) + 1) * (Real.sqrt 2 - 1) * (1 + Real.sqrt 2) = J + 1 := by
        linear_combination ((J : â„) + 1) * hinv
      have hne := hirr (f J + 1) (J + 1) (by omega)
      push_cast at hne
      have hC : ((f J : â„) + 1) * (1 + Real.sqrt 2) < (J : â„) + 1 :=
        lt_of_le_of_ne (by linarith) hne
      have hb : blk (f J + 1) = J := by
        unfold blk
        rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) (by linarith))]
        push_cast
        exact âŸ¨by linarith, hCâŸ©
      have hpar : (-1 : â„) ^ (f (f J + 1)) = (-1 : â„) ^ J := by
        have := hblk (f J + 1)
        rw [hb] at this
        conv_rhs => rw [this, pow_add, pow_mul]
        simp
      rw [hm, hps, hpar]
      push_cast
      ring
    Â· have hm : f (J + 1) = f J := by omega
      rw [hm]; ring
  have main : âˆ€ J : â„•, psum (blk J) = (if Even J then (0 : â„) else 2) + psum (f J) := by
    intro J
    induction J with
    | zero =>
      have h0 : f 0 = 0 := by simp [hf]
      have hb0 : blk 0 = 0 := by rw [hblk, h0]
      simp [hb0, h0, psum_zero]
    | succ J ih =>
      have hmono : blk J â‰¤ blk (J + 1) := by
        have : f J â‰¤ f (J + 1) := by
          rw [hf, hf]
          apply Nat.floor_le_floor
          push_cast; nlinarith
        rw [hblk, hblk]; omega
      have hw := psum_within_block J (blk (J + 1)) hmono le_rfl
      have hif : (if Even (J + 1) then (0 : â„) else 2)
          = (if Even J then (0 : â„) else 2) + 2 * (-1 : â„) ^ J := by
        rcases Nat.even_or_odd J with h | h
        Â· simp [Nat.even_add_one, h, h.neg_one_pow]
        Â· simp [Nat.even_add_one, Nat.not_even_iff_odd.2 h, h.neg_one_pow]
      rw [hw, ih, hif, hstep J, hblk (J + 1), hblk J]
      push_cast
      ring
  rw [hcard]
  exact main J

lemma card_bound (J : â„•) :
    2 * ((Finset.Icc 1 J).filter (fun m => blk m < J)).card â‰¤ J := by
  have h : (Finset.Icc 1 J).filter (fun m => blk m < J) âŠ† Finset.Icc 1 (J / 2) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm âŠ¢
    have := blk_ge m
    omega
  have hc := Finset.card_le_card h
  rw [Nat.card_Icc] at hc
  omega

theorem putnam_2020_b6
    (n : â„•)
    (npos : n > 0)
    : âˆ‘ k âˆˆ Finset.Icc 1 n, ((-1) ^ Int.floor (k * (Real.sqrt 2 - 1)) : â„) â‰¥ 0 := by
  have key : âˆ€ n : â„•, 0 â‰¤ psum n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      Â· subst h0
        exact le_of_eq psum_zero.symm
      have aux : âˆ€ J', J' â‰¤ n / 2 + 1 â†’
          0 â‰¤ psum ((Finset.Icc 1 J').filter (fun m => blk m < J')).card := by
        intro J' hJ'
        have hb := card_bound J'
        apply ih
        omega
      have aux2 : âˆ€ J', J' â‰¤ n / 2 + 1 â†’ 0 â‰¤ psum (blk J') := by
        intro J' hJ'
        rw [psum_at_block J']
        have := aux J' hJ'
        split_ifs <;> linarith
      obtain âŸ¨J, hJ1, hJ2âŸ© := exists_block n
      have hJn : 2 * J â‰¤ n := le_trans (blk_ge J) hJ1
      rcases Nat.even_or_odd J with he | ho
      Â· have h1 := psum_within_block J n hJ1 hJ2
        rw [he.neg_one_pow, one_mul] at h1
        have hcn : (blk J : â„) â‰¤ n := by exact_mod_cast hJ1
        have := aux2 J (by omega)
        linarith
      Â· have h1 := psum_within_block J n hJ1 hJ2
        have h2 := psum_within_block J (blk (J + 1)) (le_trans hJ1 hJ2) le_rfl
        rw [ho.neg_one_pow] at h1 h2
        have hcn : (n : â„) â‰¤ blk (J + 1) := by exact_mod_cast hJ2
        have := aux2 (J + 1) (by omega)
        linarith
  show 0 â‰¤ psum n
  exact key n

#print axioms putnam_2020_b6
