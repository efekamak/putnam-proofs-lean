import Mathlib

open Nat Topology Filter

-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2023_b6_solution : â„• â†’ â„¤ := (fun n : â„• => (-1) ^ (âŒˆ(n / 2 : â„š)âŒ‰â‚Š + 1) * 2 * âŒˆ(n / 2 : â„š)âŒ‰â‚Š)
/--
Let $n$ be a positive integer. For $i$ and $j$ in $\{1,2,\dots,n\}$, let $s(i,j)$ be the number of pairs $(a,b)$ of nonnegative integers satisfying $ai+bj=n$. Let $S$ be the $n$-by-$n$ matrix whose $(i,j)$ entry is $s(i,j)$. For example, when $n=5$, we have $S = \begin{bmatrix}
6 & 3 & 2 & 2 & 2 \\
3 & 0 & 1 & 0 & 1 \\
2 & 1 & 0 & 0 & 1 \\
2 & 0 & 0 & 0 & 1 \\
2 & 1 & 1 & 1 & 2
\end{bmatrix}$. Compute the determinant of $S$.
-/
def mertens (N : â„•) : â„¤ :=
  âˆ‘ m âˆˆ Finset.Icc 1 N, (ArithmeticFunction.moebius m : â„¤)

/-- s(i,j) as a finite count over k = a*(i+1) âˆˆ [0, n]. -/
def cntMat (n : â„•) : Matrix (Fin n) (Fin n) â„¤ :=
  Matrix.of fun i j =>
    (((Finset.range (n + 1)).filter
      (fun k => (i.1 + 1) âˆ£ k âˆ§ (j.1 + 1) âˆ£ (n - k))).card : â„¤)

/-- Divisibility matrix A i k = [i+1 âˆ£ k+1]; upper unitriangular. -/
def divMat (n : â„•) : Matrix (Fin n) (Fin n) â„¤ :=
  Matrix.of fun i k => if (i.1 + 1) âˆ£ (k.1 + 1) then (1 : â„¤) else 0

/-- Solution of A u = 1: u_k = M(âŒŠn/(k+1)âŒ‹). -/
def uVec (n : â„•) : Fin n â†’ â„¤ := fun k => mertens (n / (k.1 + 1))

/-- Middle factor Q = P + e_n uáµ€ + u e_náµ€. -/
def qMat (n : â„•) (u : Fin n â†’ â„¤) : Matrix (Fin n) (Fin n) â„¤ :=
  Matrix.of fun k l =>
    (if k.1 + l.1 + 2 = n then (1 : â„¤) else 0)
      + (if k.1 = n - 1 then u l else 0)
      + (if l.1 = n - 1 then u k else 0)

lemma tsum_eq_cnt (n : â„•) (i j : Fin n) :
    (âˆ‘' a : â„•, âˆ‘' b : â„•,
      if a * (i.1 + 1) + b * (j.1 + 1) = (n : â„¤) then (1 : â„¤) else 0)
      = cntMat n i j := by
  have hi : 0 < i.1 + 1 := Nat.succ_pos _
  have hj : 0 < j.1 + 1 := Nat.succ_pos _
  have inner : âˆ€ a : â„•, (âˆ‘' b : â„•, if a * (i.1 + 1) + b * (j.1 + 1) = (n : â„¤) then (1 : â„¤) else 0)
      = if (a * (i.1 + 1) â‰¤ n âˆ§ (j.1 + 1) âˆ£ (n - a * (i.1 + 1))) then 1 else 0 := by
    intro a
    split_ifs with h
    Â· obtain âŸ¨h1, c, hcâŸ© := h
      have hc' : ((n - a * (i.1 + 1) : â„•) : â„¤) = (((j.1 + 1) * c : â„•) : â„¤) := by rw [hc]
      rw [Nat.cast_sub h1] at hc'
      push_cast at hc'
      rw [tsum_eq_single c]
      Â· rw [if_pos]
        linarith
      Â· intro b hb
        rw [if_neg]
        intro h
        apply hb
        have h3 : ((j.1 : â„¤) + 1) * b = ((j.1 : â„¤) + 1) * c := by linarith
        have h4 := mul_left_cancelâ‚€ (by positivity) h3
        exact_mod_cast h4
    Â· have hz : âˆ€ b : â„•, (if a * (i.1 + 1) + b * (j.1 + 1) = (n : â„¤) then (1 : â„¤) else 0) = 0 := by
        intro b
        rw [if_neg]
        intro heq
        apply h
        have hnn : (0 : â„¤) â‰¤ b * ((j.1 : â„¤) + 1) := by positivity
        have h1 : a * (i.1 + 1) â‰¤ n := by
          zify
          linarith
        refine âŸ¨h1, b, ?_âŸ©
        zify [h1]
        linarith
      simp only [hz, tsum_zero]
  have e1 : (âˆ‘' a : â„•, âˆ‘' b : â„•,
      if a * (i.1 + 1) + b * (j.1 + 1) = (n : â„¤) then (1 : â„¤) else 0)
      = âˆ‘' a : â„•, (if (a * (i.1 + 1) â‰¤ n âˆ§ (j.1 + 1) âˆ£ (n - a * (i.1 + 1))) then (1 : â„¤) else 0) :=
    tsum_congr inner
  rw [e1, tsum_eq_sum (s := Finset.range (n + 1))]
  Â· rw [Finset.sum_boole]
    simp only [cntMat, Matrix.of_apply]
    congr 1
    apply Finset.card_bij (fun a _ => a * (i.1 + 1))
    Â· intro a ha
      simp only [Finset.mem_filter, Finset.mem_range] at ha âŠ¢
      obtain âŸ¨_, h1, h2âŸ© := ha
      exact âŸ¨Nat.lt_succ_of_le h1, dvd_mul_left _ _, h2âŸ©
    Â· intro a1 _ a2 _ h
      exact Nat.eq_of_mul_eq_mul_right hi h
    Â· intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      obtain âŸ¨hk1, âŸ¨c, hcâŸ©, h2âŸ© := hk
      have hck : c * (i.1 + 1) = k := by rw [hc]; ring
      refine âŸ¨c, ?_, hckâŸ©
      simp only [Finset.mem_filter, Finset.mem_range]
      have hc2 : c â‰¤ c * (i.1 + 1) := Nat.le_mul_of_pos_right c hi
      rw [hck]
      exact âŸ¨by omega, by omega, h2âŸ©
  Â· intro b hb
    rw [if_neg]
    rintro âŸ¨h1, _âŸ©
    apply hb
    have : b â‰¤ b * (i.1 + 1) := Nat.le_mul_of_pos_right b hi
    simp only [Finset.mem_range]
    omega

lemma mertens_key (N : â„•) (hN : 1 â‰¤ N) :
    âˆ‘ t âˆˆ Finset.Icc 1 N, mertens (N / t) = 1 := by
  have hdiv : âˆ€ m : â„•, âˆ‘ d âˆˆ m.divisors, (ArithmeticFunction.moebius d : â„¤)
      = if m = 1 then 1 else 0 := by
    intro m
    have := congrArg (fun f : ArithmeticFunction â„¤ => f m)
      ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at this
    exact this
  have hcard : âˆ€ d, ((Finset.Icc 1 N).filter (fun m => d âˆ£ m)).card = N / d := by
    intro d
    have hI : Finset.Icc 1 N = Finset.Ioc 0 N := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hI]; exact Nat.Ioc_filter_dvd_card_eq_div N d
  have h1 : âˆ‘ t âˆˆ Finset.Icc 1 N, âˆ‘ s âˆˆ Finset.Icc 1 (N / t),
        (ArithmeticFunction.moebius s : â„¤)
      = âˆ‘ s âˆˆ Finset.Icc 1 N, âˆ‘ t âˆˆ Finset.Icc 1 (N / s),
        (ArithmeticFunction.moebius s : â„¤) := by
    apply Finset.sum_comm'
    intro t s
    simp only [Finset.mem_Icc]
    constructor
    Â· rintro âŸ¨âŸ¨ht1, ht2âŸ©, hs1, hs2âŸ©
      have h := (Nat.le_div_iff_mul_le (by omega : 0 < t)).1 hs2
      refine âŸ¨âŸ¨ht1, (Nat.le_div_iff_mul_le (by omega : 0 < s)).2 (by rw [mul_comm]; exact h)âŸ©,
        hs1, by nlinarithâŸ©
    Â· rintro âŸ¨âŸ¨ht1, ht2âŸ©, hs1, hs2âŸ©
      have h := (Nat.le_div_iff_mul_le (by omega : 0 < s)).1 ht2
      refine âŸ¨âŸ¨ht1, by nlinarithâŸ©, hs1,
        (Nat.le_div_iff_mul_le (by omega : 0 < t)).2 (by rw [mul_comm]; exact h)âŸ©
  have h2 : âˆ‘ m âˆˆ Finset.Icc 1 N, âˆ‘ d âˆˆ m.divisors, (ArithmeticFunction.moebius d : â„¤)
      = âˆ‘ d âˆˆ Finset.Icc 1 N, âˆ‘ m âˆˆ (Finset.Icc 1 N).filter (fun m => d âˆ£ m),
        (ArithmeticFunction.moebius d : â„¤) := by
    apply Finset.sum_comm'
    intro m d
    simp only [Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors]
    constructor
    Â· rintro âŸ¨âŸ¨h1, h2âŸ©, hd, hmâŸ©
      have := Nat.le_of_dvd h1 hd
      exact âŸ¨âŸ¨âŸ¨h1, h2âŸ©, hdâŸ©, Nat.pos_of_dvd_of_pos hd h1, by omegaâŸ©
    Â· rintro âŸ¨âŸ¨âŸ¨h1, h2âŸ©, hdâŸ©, h3, h4âŸ©
      exact âŸ¨âŸ¨h1, h2âŸ©, hd, by omegaâŸ©
  unfold mertens
  calc âˆ‘ t âˆˆ Finset.Icc 1 N, âˆ‘ s âˆˆ Finset.Icc 1 (N / t), (ArithmeticFunction.moebius s : â„¤)
      = âˆ‘ s âˆˆ Finset.Icc 1 N, âˆ‘ t âˆˆ Finset.Icc 1 (N / s),
        (ArithmeticFunction.moebius s : â„¤) := h1
    _ = âˆ‘ d âˆˆ Finset.Icc 1 N, âˆ‘ m âˆˆ (Finset.Icc 1 N).filter (fun m => d âˆ£ m),
        (ArithmeticFunction.moebius d : â„¤) := by
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.sum_const, Finset.sum_const, Nat.card_Icc, hcard d]
      simp
    _ = âˆ‘ m âˆˆ Finset.Icc 1 N, âˆ‘ d âˆˆ m.divisors, (ArithmeticFunction.moebius d : â„¤) := h2.symm
    _ = âˆ‘ m âˆˆ Finset.Icc 1 N, (if m = 1 then (1 : â„¤) else 0) :=
        Finset.sum_congr rfl (fun m _ => hdiv m)
    _ = 1 := by
      rw [Finset.sum_ite_eq']
      simp [hN]

lemma mertens_stepA (g : â„• â†’ â„¤) (n : â„•) :
    âˆ‘ k âˆˆ Finset.range n, g (k + 1) = âˆ‘ m âˆˆ Finset.Icc 1 n, g m := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

lemma mertens_stepB (d n : â„•) (hd : 0 < d) :
    âˆ‘ m âˆˆ (Finset.Icc 1 n).filter (fun m => d âˆ£ m), mertens (n / m)
      = âˆ‘ t âˆˆ Finset.Icc 1 (n / d), mertens ((n / d) / t) := by
  symm
  apply Finset.sum_nbij' (fun t => d * t) (fun m => m / d)
  Â· intro t ht
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht âŠ¢
    obtain âŸ¨h1, h2âŸ© := ht
    have := (Nat.le_div_iff_mul_le hd).1 h2
    refine âŸ¨âŸ¨?_, by rw [mul_comm]; exact thisâŸ©, dvd_mul_right d tâŸ©
    exact Nat.mul_pos hd h1
  Â· intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm âŠ¢
    obtain âŸ¨âŸ¨h1, h2âŸ©, c, rflâŸ© := hm
    rw [Nat.mul_div_cancel_left c hd]
    refine âŸ¨?_, (Nat.le_div_iff_mul_le hd).2 (by rw [mul_comm]; exact h2)âŸ©
    rcases Nat.eq_zero_or_pos c with rfl | h
    Â· simp at h1
    Â· exact h
  Â· intro t ht
    exact Nat.mul_div_cancel_left t hd
  Â· intro m hm
    simp only [Finset.mem_filter] at hm
    exact Nat.mul_div_cancel' hm.2
  Â· intro t ht
    rw [Nat.div_div_eq_div_mul]

lemma divMat_mulVec_uVec (n : â„•) :
    Matrix.mulVec (divMat n) (uVec n) = 1 := by
  funext i
  have hd : 0 < i.1 + 1 := Nat.succ_pos _
  have hi := i.isLt
  show âˆ‘ k : Fin n, (if (i.1 + 1) âˆ£ (k.1 + 1) then (1 : â„¤) else 0) * mertens (n / (k.1 + 1)) = 1
  have e : âˆ€ k : Fin n, (if (i.1 + 1) âˆ£ (k.1 + 1) then (1 : â„¤) else 0) * mertens (n / (k.1 + 1))
      = if (i.1 + 1) âˆ£ (k.1 + 1) then mertens (n / (k.1 + 1)) else 0 := by
    intro k; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun k _ => e k)]
  have h3 : âˆ‘ m âˆˆ Finset.Icc 1 n, (if (i.1 + 1) âˆ£ m then mertens (n / m) else 0) = 1 := by
    rw [â† Finset.sum_filter, mertens_stepB _ _ hd]
    exact mertens_key (n / (i.1 + 1)) ((Nat.le_div_iff_mul_le hd).2 (by omega))
  exact (Fin.sum_univ_eq_sum_range
    (fun k => if (i.1 + 1) âˆ£ (k + 1) then mertens (n / (k + 1)) else 0) n).trans
    ((mertens_stepA (fun m => if (i.1 + 1) âˆ£ m then mertens (n / m) else 0) n).trans h3)

lemma cnt_factor (n : â„•) (hn : 0 < n) (u : Fin n â†’ â„¤)
    (hu : Matrix.mulVec (divMat n) u = 1) :
    cntMat n = divMat n * qMat n u * (divMat n).transpose := by
  obtain âŸ¨m, rflâŸ© : âˆƒ m, n = m + 1 := âŸ¨n - 1, by omegaâŸ©
  have hsplit : âˆ€ g : â„• â†’ â„¤, âˆ‘ k âˆˆ Finset.range (m+1+1), g k
      = g (m+1) + âˆ‘ k âˆˆ Finset.range m, g (k+1) + g 0 := by
    intro g
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    ring
  have hcore : âˆ€ a b : â„•,
      (âˆ‘ l âˆˆ Finset.range (m+1), âˆ‘ k âˆˆ Finset.range (m+1),
        (if a âˆ£ k+1 then (1:â„¤) else 0) * (if b âˆ£ l+1 then (1:â„¤) else 0)
          * (if k + l + 2 = m + 1 then (1:â„¤) else 0))
      + (if a âˆ£ m+1 then (1:â„¤) else 0) + (if b âˆ£ m+1 then (1:â„¤) else 0)
      = (((Finset.range (m+1+1)).filter (fun k => a âˆ£ k âˆ§ b âˆ£ (m+1-k))).card : â„¤) := by
    intro a b
    have hmid : âˆ€ k âˆˆ Finset.range m, âˆ‘ l âˆˆ Finset.range (m+1),
        (if a âˆ£ k+1 then (1:â„¤) else 0) * (if b âˆ£ l+1 then (1:â„¤) else 0)
          * (if k + l + 2 = m + 1 then (1:â„¤) else 0)
        = (if a âˆ£ k+1 âˆ§ b âˆ£ m+1-(k+1) then (1:â„¤) else 0) := by
      intro k hk
      have hk' : k < m := Finset.mem_range.mp hk
      rw [Finset.sum_eq_single (m-1-k)]
      Â· have e1 : k + (m-1-k) + 2 = m+1 := by omega
        have e2 : m+1-(k+1) = m-1-k+1 := by omega
        rw [if_pos e1, e2]
        by_cases h1 : a âˆ£ k+1 <;> by_cases h2 : b âˆ£ m-1-k+1 <;> simp [h1, h2]
      Â· intro l _ hl
        have : Â¬ (k + l + 2 = m+1) := by omega
        rw [if_neg this, mul_zero]
      Â· intro h
        exfalso
        apply h
        rw [Finset.mem_range]
        omega
    have hT : (âˆ‘ l âˆˆ Finset.range (m+1), âˆ‘ k âˆˆ Finset.range (m+1),
        (if a âˆ£ k+1 then (1:â„¤) else 0) * (if b âˆ£ l+1 then (1:â„¤) else 0)
          * (if k + l + 2 = m + 1 then (1:â„¤) else 0))
        = âˆ‘ k âˆˆ Finset.range m, (if a âˆ£ k+1 âˆ§ b âˆ£ m+1-(k+1) then (1:â„¤) else 0) := by
      rw [Finset.sum_comm, Finset.sum_range_succ]
      have h0 : âˆ‘ l âˆˆ Finset.range (m+1),
          (if a âˆ£ m+1 then (1:â„¤) else 0) * (if b âˆ£ l+1 then (1:â„¤) else 0)
            * (if m + l + 2 = m + 1 then (1:â„¤) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro l _
        have : Â¬ (m + l + 2 = m+1) := by omega
        rw [if_neg this, mul_zero]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl hmid
    have hc : (((Finset.range (m+1+1)).filter (fun k => a âˆ£ k âˆ§ b âˆ£ (m+1-k))).card : â„¤)
        = âˆ‘ x âˆˆ Finset.range (m+1+1), if a âˆ£ x âˆ§ b âˆ£ m+1-x then (1:â„¤) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl (fun x _ => by split_ifs <;> simp)
    have hR := hsplit (fun k => if a âˆ£ k âˆ§ b âˆ£ m+1-k then (1:â„¤) else 0)
    have e1 : (if a âˆ£ m+1 âˆ§ b âˆ£ m+1-(m+1) then (1:â„¤) else 0) = if a âˆ£ m+1 then 1 else 0 := by
      simp
    have e2 : (if a âˆ£ 0 âˆ§ b âˆ£ m+1-0 then (1:â„¤) else 0) = if b âˆ£ m+1 then 1 else 0 := by
      simp
    rw [hc, hR, e1, e2, hT]
    ring
  ext i j
  have hAj : âˆ‘ l : Fin (m+1), divMat (m+1) j l * u l = 1 := congrFun hu j
  have hAi : âˆ‘ k : Fin (m+1), divMat (m+1) i k * u k = 1 := congrFun hu i
  have h1 : (divMat (m+1) * qMat (m+1) u * (divMat (m+1)).transpose) i j
      = âˆ‘ l : Fin (m+1), âˆ‘ k : Fin (m+1),
        (divMat (m+1) i k * divMat (m+1) j l * (if k.1 + l.1 + 2 = m + 1 then (1:â„¤) else 0)
        + divMat (m+1) i k * divMat (m+1) j l * (if k.1 = m then u l else 0)
        + divMat (m+1) i k * divMat (m+1) j l * (if l.1 = m then u k else 0)) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ => ?_))
    simp only [qMat, Matrix.of_apply, Nat.add_sub_cancel]
    first | ring1 | (split_ifs <;> ring)
  have hT1 : âˆ‘ l : Fin (m+1), âˆ‘ k : Fin (m+1),
        divMat (m+1) i k * divMat (m+1) j l * (if k.1 + l.1 + 2 = m + 1 then (1:â„¤) else 0)
      = âˆ‘ l âˆˆ Finset.range (m+1), âˆ‘ k âˆˆ Finset.range (m+1),
        (if i.1+1 âˆ£ k+1 then (1:â„¤) else 0) * (if j.1+1 âˆ£ l+1 then (1:â„¤) else 0)
          * (if k + l + 2 = m + 1 then (1:â„¤) else 0) := by
    simp only [Finset.sum_range] <;> rfl
  have hT2 : âˆ‘ l : Fin (m+1), âˆ‘ k : Fin (m+1),
        divMat (m+1) i k * divMat (m+1) j l * (if k.1 = m then u l else 0)
      = divMat (m+1) i (Fin.last m) := by
    have h : âˆ€ l : Fin (m+1), âˆ‘ k : Fin (m+1),
        divMat (m+1) i k * divMat (m+1) j l * (if k.1 = m then u l else 0)
        = divMat (m+1) i (Fin.last m) * (divMat (m+1) j l * u l) := by
      intro l
      rw [Finset.sum_eq_single (Fin.last m)]
      Â· have hl : (Fin.last m).1 = m := rfl
        rw [if_pos hl]
        ring
      Â· intro k _ hk
        have : k.1 â‰  m := fun h => hk (Fin.ext h)
        rw [if_neg this, mul_zero]
      Â· intro h
        exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl (fun l _ => h l), â† Finset.mul_sum, hAj, mul_one]
  have hT3 : âˆ‘ l : Fin (m+1), âˆ‘ k : Fin (m+1),
        divMat (m+1) i k * divMat (m+1) j l * (if l.1 = m then u k else 0)
      = divMat (m+1) j (Fin.last m) := by
    rw [Finset.sum_eq_single (Fin.last m)]
    Â· have hl : (Fin.last m).1 = m := rfl
      have e : âˆ€ k : Fin (m+1), divMat (m+1) i k * divMat (m+1) j (Fin.last m)
          * (if (Fin.last m).1 = m then u k else 0)
          = divMat (m+1) j (Fin.last m) * (divMat (m+1) i k * u k) := by
        intro k
        rw [if_pos hl]
        ring
      rw [Finset.sum_congr rfl (fun k _ => e k), â† Finset.mul_sum, hAi, mul_one]
    Â· intro l _ hl
      have : l.1 â‰  m := fun h => hl (Fin.ext h)
      apply Finset.sum_eq_zero
      intro k _
      rw [if_neg this, mul_zero]
    Â· intro h
      exact absurd (Finset.mem_univ _) h
  rw [h1]
  simp only [Finset.sum_add_distrib]
  rw [hT1, hT2, hT3]
  have hc := hcore (i.1+1) (j.1+1)
  have e1 : divMat (m+1) i (Fin.last m) = if i.1+1 âˆ£ m+1 then (1:â„¤) else 0 := rfl
  have e2 : divMat (m+1) j (Fin.last m) = if j.1+1 âˆ£ m+1 then (1:â„¤) else 0 := rfl
  rw [e1, e2]
  simp only [cntMat, Matrix.of_apply]
  exact hc.symm

lemma det_divMat (n : â„•) : (divMat n).det = 1 := by
  have h : (divMat n).BlockTriangular id := by
    intro i j hij
    have hij' : (j : â„•) < i := hij
    simp only [divMat, Matrix.of_apply]
    rw [if_neg]
    intro hd
    have := Nat.le_of_dvd (Nat.succ_pos _) hd
    omega
  rw [Matrix.det_of_upperTriangular h]
  simp [divMat]

lemma det_qMat (n : â„•) (hn : 0 < n) :
    (qMat n (uVec n)).det = putnam_2023_b6_solution n := by
  have hpar : âˆ€ m : â„•, ((-1:â„¤)) ^ m * (-1) ^ (m / 2) = (-1) ^ ((m + 1) / 2) := by
    intro m
    rcases Nat.even_or_odd' m with âŸ¨s, rfl | rflâŸ©
    Â· have h1 : 2 * s / 2 = s := by omega
      have h2 : (2 * s + 1) / 2 = s := by omega
      have e : ((-1:â„¤)) ^ (2 * s) = 1 := by rw [pow_mul]; norm_num
      rw [h1, h2, e, one_mul]
    Â· have h1 : (2 * s + 1) / 2 = s := by omega
      have h2 : (2 * s + 1 + 1) / 2 = s + 1 := by omega
      have e : ((-1:â„¤)) ^ (2 * s) = 1 := by rw [pow_mul]; norm_num
      rw [h1, h2, pow_succ ((-1:â„¤)) (2 * s), e, pow_succ ((-1:â„¤)) s]
      ring
  have hJ : âˆ€ m : â„•, (Matrix.of fun (i j : Fin m) => if i.1 + j.1 + 1 = m then (1:â„¤) else 0).det
      = (-1) ^ (m / 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsub : (Matrix.of fun (i j : Fin (m+1)) => if i.1 + j.1 + 1 = m + 1 then (1:â„¤) else 0).submatrix
          Fin.succ (Fin.last m).succAbove
          = Matrix.of fun (i j : Fin m) => if i.1 + j.1 + 1 = m then (1:â„¤) else 0 := by
        ext i j
        simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last, Fin.val_succ,
          Fin.coe_castSucc]
        split_ifs <;> omega
      rw [Matrix.det_succ_row_zero]
      simp only [Matrix.of_apply]
      rw [Finset.sum_eq_single (Fin.last m)]
      Â· rw [hsub, ih]
        simpa using hpar m
      Â· intro j _ hj
        have hj' : j.1 â‰  m := fun h => hj (Fin.ext (by simpa using h))
        simp [hj']
      Â· intro h
        exact absurd (Finset.mem_univ _) h
  have hdiv : âˆ€ a b q : â„•, 0 < b â†’ q * b â‰¤ a â†’ a < (q + 1) * b â†’ a / b = q := by
    intro a b q hb h1 h2
    first
      | exact Nat.div_eq_of_lt_le h1 h2
      | exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).2 h2))
          ((Nat.le_div_iff_mul_le hb).2 h1)
  have hM1 : mertens 1 = 1 := by
    first
      | simp [mertens]
      | (unfold mertens
         rw [Finset.Icc_self, Finset.sum_singleton]
         exact ArithmeticFunction.moebius_apply_one)
  have hM2 : mertens 2 = 0 := by
    have h2 : (ArithmeticFunction.moebius 2 : â„¤) = -1 :=
      ArithmeticFunction.moebius_apply_prime Nat.prime_two
    have hI : Finset.Icc 1 2 = ({1, 2} : Finset â„•) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    unfold mertens
    rw [hI, Finset.sum_pair (by norm_num), h2]
    first
      | simp
      | simp [ArithmeticFunction.moebius_apply_one]
  have key : âˆ€ (m : â„•) (u : Fin (m+1) â†’ â„¤), (qMat (m+1) u).det =
      (-1) ^ (m / 2) * (2 * u (Fin.last m) -
        âˆ‘ i : Fin m, u (Fin.castSucc i) * u (Fin.castSucc (Fin.rev i))) := by
    intro m u
    obtain âŸ¨Q, hQeâŸ© : âˆƒ Q : Matrix (Fin (m+1)) (Fin (m+1)) â„¤, Q = qMat (m+1) u := âŸ¨_, rflâŸ©
    rw [â† hQe]
    have hQ : âˆ€ k l : Fin (m+1), Q k l = (if k.1 + l.1 + 2 = m + 1 then (1:â„¤) else 0)
        + (if k.1 = m then u l else 0) + (if l.1 = m then u k else 0) := by
      intro k l
      rw [hQe]
      first | rfl | simp [qMat]
    obtain âŸ¨c, hcc, hclâŸ© : âˆƒ c : Fin (m+1) â†’ â„¤,
        (âˆ€ i : Fin m, c (Fin.castSucc i) = u (Fin.castSucc (Fin.rev i))) âˆ§ c (Fin.last m) = 0 :=
      âŸ¨Fin.snoc (Î± := fun _ => â„¤) (fun i : Fin m => u (Fin.castSucc (Fin.rev i))) 0,
        fun i => by simp, by simpâŸ©
    obtain âŸ¨E, hEâŸ© : âˆƒ E : Matrix (Fin (m+1)) (Fin (m+1)) â„¤, âˆ€ k l, E k l =
        (if k = l then (1:â„¤) else 0) - (if l = Fin.last m then c k else 0) :=
      âŸ¨Matrix.of fun k l => (if k = l then (1:â„¤) else 0) - (if l = Fin.last m then c k else 0),
        fun k l => rflâŸ©
    have hQcc : âˆ€ i j : Fin m, Q (Fin.castSucc i) (Fin.castSucc j)
        = if i.1 + j.1 + 2 = m + 1 then (1:â„¤) else 0 := by
      intro i j
      have hi := i.2
      have hj := j.2
      rw [hQ]
      simp only [Fin.coe_castSucc]
      split_ifs <;> omega
    have hQcl : âˆ€ i : Fin m, Q (Fin.castSucc i) (Fin.last m) = u (Fin.castSucc i) := by
      intro i
      have hi := i.2
      rw [hQ]
      simp only [Fin.coe_castSucc, Fin.val_last]
      split_ifs <;> omega
    have hQlc : âˆ€ j : Fin m, Q (Fin.last m) (Fin.castSucc j) = u (Fin.castSucc j) := by
      intro j
      have hj := j.2
      rw [hQ]
      simp only [Fin.coe_castSucc, Fin.val_last]
      split_ifs <;> omega
    have hQll : Q (Fin.last m) (Fin.last m) = 2 * u (Fin.last m) := by
      rw [hQ]
      simp only [Fin.val_last]
      split_ifs <;> omega
    have hlast_ne : âˆ€ j : Fin m, (Fin.castSucc j : Fin (m+1)) â‰  Fin.last m :=
      fun j => (Fin.castSucc_lt_last j).ne
    have hN1 : âˆ€ (a : Fin (m+1)) (j : Fin m), (Q * E) a (Fin.castSucc j) = Q a (Fin.castSucc j) := by
      intro a j
      rw [Matrix.mul_apply]
      simp [hE, hlast_ne j]
    have hN2 : âˆ€ a : Fin (m+1), (Q * E) a (Fin.last m) = Q a (Fin.last m) - âˆ‘ k, Q a k * c k := by
      intro a
      rw [Matrix.mul_apply]
      simp [hE, mul_sub, Finset.sum_sub_distrib]
    have hsumc : âˆ€ i : Fin m, âˆ‘ j : Fin m, (if i.1 + j.1 + 2 = m + 1 then (1:â„¤) else 0)
        * u (Fin.castSucc (Fin.rev j)) = u (Fin.castSucc i) := by
      intro i
      have hi := i.2
      have key2 : âˆ€ j : Fin m, (if i.1 + j.1 + 2 = m + 1 then (1:â„¤) else 0)
          * u (Fin.castSucc (Fin.rev j)) = if j = Fin.rev i then u (Fin.castSucc i) else 0 := by
        intro j
        have hj := j.2
        have hr : (Fin.rev i).1 = m - (i.1 + 1) := Fin.val_rev i
        by_cases h : i.1 + j.1 + 2 = m + 1
        Â· have hjr : j = Fin.rev i := Fin.ext (by omega)
          rw [if_pos h, if_pos hjr, hjr, Fin.rev_rev]
          try ring
        Â· have hjr : j â‰  Fin.rev i := fun hh => h (by rw [hh]; omega)
          rw [if_neg h, if_neg hjr]
          try ring
      simp only [key2]
      simp
    have hcol : âˆ€ i : Fin m, (Q * E) (Fin.castSucc i) (Fin.last m) = 0 := by
      intro i
      rw [hN2, Fin.sum_univ_castSucc, hcl, hQcl i]
      have h1 : âˆ‘ j : Fin m, Q (Fin.castSucc i) (Fin.castSucc j) * c (Fin.castSucc j)
          = u (Fin.castSucc i) := by
        simp only [hcc, hQcc]
        exact hsumc i
      rw [h1]
      ring
    have hNll : (Q * E) (Fin.last m) (Fin.last m) = 2 * u (Fin.last m) -
        âˆ‘ i : Fin m, u (Fin.castSucc i) * u (Fin.castSucc (Fin.rev i)) := by
      rw [hN2, Fin.sum_univ_castSucc, hcl, hQll]
      have h1 : âˆ‘ j : Fin m, Q (Fin.last m) (Fin.castSucc j) * c (Fin.castSucc j)
          = âˆ‘ i : Fin m, u (Fin.castSucc i) * u (Fin.castSucc (Fin.rev i)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hQlc j, hcc j]
      rw [h1]
      ring
    have hEtri : E.BlockTriangular id := by
      intro i j hij
      have hij' : j < i := hij
      have h1 : i â‰  j := hij'.ne'
      have h2 : j â‰  Fin.last m := (lt_of_lt_of_le hij' (Fin.le_last i)).ne
      simp [hE, h1, h2]
    have hEdiag : âˆ€ i, E i i = 1 := by
      intro i
      by_cases h : i = Fin.last m
      Â· subst h
        rw [hE]
        simp [hcl]
      Â· rw [hE]
        simp [h]
    have hdetE : E.det = 1 := by
      rw [Matrix.det_of_upperTriangular hEtri]
      exact Finset.prod_eq_one (fun i _ => hEdiag i)
    have hdet : Q.det = (Q * E).det := by
      rw [Matrix.det_mul, hdetE, mul_one]
    have hsub : (Q * E).submatrix (Fin.last m).succAbove (Fin.last m).succAbove
        = Matrix.of fun (i j : Fin m) => if i.1 + j.1 + 1 = m then (1:â„¤) else 0 := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, hN1, hQcc, Matrix.of_apply]
      split_ifs <;> omega
    have hp : âˆ€ k : â„•, ((-1:â„¤)) ^ (k + k) = 1 := by
      intro k
      rw [â† two_mul, pow_mul]
      norm_num
    rw [hdet, Matrix.det_succ_column _ (Fin.last m), Fin.sum_univ_castSucc]
    simp only [hcol, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
    rw [hsub, hJ m, hNll]
    simp only [Fin.val_last, hp]
    ring
  have hTgen : âˆ€ (m : â„•) (v : Fin m â†’ â„¤), (âˆ€ i : Fin m, m < 2 * i.1 + 1 â†’ v i = 1) â†’
      (âˆ€ i : Fin m, 2 * i.1 + 1 = m â†’ v i = 0) â†’ âˆ‘ i, v i = 0 â†’
      âˆ‘ i : Fin m, v i * v (Fin.rev i) = -2 * ((m / 2 : â„•) : â„¤) := by
    intro m v hbig hmid hs
    have hpt : âˆ€ i : Fin m, v i * v (Fin.rev i) =
        (if m < 2 * i.1 + 1 then v (Fin.rev i) else 0) + (if 2 * i.1 + 1 < m then v i else 0) := by
      intro i
      have hi := i.2
      have hr : (Fin.rev i).1 = m - (i.1 + 1) := Fin.val_rev i
      rcases lt_trichotomy m (2 * i.1 + 1) with h | h | h
      Â· rw [hbig i h, if_pos h, if_neg (show Â¬ (2 * i.1 + 1 < m) by omega)]
        try ring
      Â· rw [hmid i h.symm, if_neg (show Â¬ (m < 2 * i.1 + 1) by omega),
          if_neg (show Â¬ (2 * i.1 + 1 < m) by omega)]
        try ring
      Â· have h1 : v (Fin.rev i) = 1 := hbig (Fin.rev i) (by omega)
        rw [h1, if_neg (show Â¬ (m < 2 * i.1 + 1) by omega), if_pos h]
        try ring
    have hsplit : âˆ‘ i : Fin m, v i * v (Fin.rev i) =
        âˆ‘ i : Fin m, (if m < 2 * i.1 + 1 then v (Fin.rev i) else 0)
          + âˆ‘ i : Fin m, (if 2 * i.1 + 1 < m then v i else 0) := by
      rw [â† Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => hpt i)
    have hflip : âˆ‘ i : Fin m, (if m < 2 * i.1 + 1 then v (Fin.rev i) else 0)
        = âˆ‘ i : Fin m, (if 2 * i.1 + 1 < m then v i else 0) := by
      refine Fintype.sum_equiv (âŸ¨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_revâŸ© : Fin m â‰ƒ Fin m)
        _ _ (fun i => ?_)
      have hi := i.2
      have hr : (Fin.rev i).1 = m - (i.1 + 1) := Fin.val_rev i
      show (if m < 2 * i.1 + 1 then v (Fin.rev i) else 0)
        = (if 2 * (Fin.rev i).1 + 1 < m then v (Fin.rev i) else 0)
      by_cases h1 : m < 2 * i.1 + 1
      Â· rw [if_pos h1, if_pos (show 2 * (Fin.rev i).1 + 1 < m by omega)]
      Â· rw [if_neg h1, if_neg (show Â¬ (2 * (Fin.rev i).1 + 1 < m) by omega)]
    have hcount : âˆ‘ i : Fin m, (if m < 2 * i.1 + 1 then (1:â„¤) else 0) = ((m / 2 : â„•) : â„¤) := by
      have hfil : Finset.filter (fun i : â„• => m < 2 * i + 1) (Finset.range m)
          = Finset.Ico ((m + 1) / 2) m := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      have hc : (Finset.filter (fun i : â„• => m < 2 * i + 1) (Finset.range m)).card = m / 2 := by
        rw [hfil, Nat.card_Ico]
        omega
      rw [Fin.sum_univ_eq_sum_range (fun i : â„• => if m < 2 * i + 1 then (1:â„¤) else 0) m,
        Finset.sum_boole, hc]
    have hv_eq : âˆ€ i : Fin m, v i = (if 2 * i.1 + 1 < m then v i else 0)
        + (if m < 2 * i.1 + 1 then (1:â„¤) else 0) := by
      intro i
      rcases lt_trichotomy m (2 * i.1 + 1) with h | h | h
      Â· rw [hbig i h, if_neg (show Â¬ (2 * i.1 + 1 < m) by omega), if_pos h]
        try ring
      Â· rw [hmid i h.symm, if_neg (show Â¬ (2 * i.1 + 1 < m) by omega),
          if_neg (show Â¬ (m < 2 * i.1 + 1) by omega)]
        try ring
      Â· rw [if_pos h, if_neg (show Â¬ (m < 2 * i.1 + 1) by omega)]
        try ring
    have h3 : âˆ‘ i : Fin m, v i = âˆ‘ i : Fin m, (if 2 * i.1 + 1 < m then v i else 0)
        + âˆ‘ i : Fin m, (if m < 2 * i.1 + 1 then (1:â„¤) else 0) := by
      rw [â† Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => hv_eq i)
    rw [hs, hcount] at h3
    rw [hsplit, hflip]
    linarith
  obtain âŸ¨m, rflâŸ© : âˆƒ m, n = m + 1 := âŸ¨n - 1, by omegaâŸ©
  rw [key m (uVec (m+1))]
  have hlast1 : uVec (m+1) (Fin.last m) = 1 := by
    show mertens ((m+1) / (m+1)) = 1
    rw [Nat.div_self (by omega), hM1]
  have hbig : âˆ€ i : Fin m, m < 2 * i.1 + 1 â†’ uVec (m+1) (Fin.castSucc i) = 1 := by
    intro i h
    have hi := i.2
    show mertens ((m+1) / (i.1+1)) = 1
    rw [hdiv (m+1) (i.1+1) 1 (by omega) (by omega) (by omega), hM1]
  have hmid : âˆ€ i : Fin m, 2 * i.1 + 1 = m â†’ uVec (m+1) (Fin.castSucc i) = 0 := by
    intro i h
    have hi := i.2
    show mertens ((m+1) / (i.1+1)) = 0
    rw [hdiv (m+1) (i.1+1) 2 (by omega) (by omega) (by omega), hM2]
  have hsum1 : âˆ‘ j : Fin (m+1), uVec (m+1) j = 1 := by
    have h := congrFun (divMat_mulVec_uVec (m+1)) (âŸ¨0, by omegaâŸ© : Fin (m+1))
    first
      | simpa [Matrix.mulVec, dotProduct, divMat] using h
      | simpa [Matrix.mulVec, Matrix.dotProduct, divMat] using h
  have hvsum : âˆ‘ i : Fin m, uVec (m+1) (Fin.castSucc i) = 0 := by
    have h := hsum1
    rw [Fin.sum_univ_castSucc, hlast1] at h
    linarith
  have hT : âˆ‘ i : Fin m, uVec (m+1) (Fin.castSucc i) * uVec (m+1) (Fin.castSucc (Fin.rev i))
      = -2 * ((m / 2 : â„•) : â„¤) :=
    hTgen m (fun i => uVec (m+1) (Fin.castSucc i)) hbig hmid hvsum
  rw [hlast1, hT]
  have hceil : âŒˆ(((m+1 : â„•) : â„š) / 2)âŒ‰â‚Š = m / 2 + 1 := by
    rw [Nat.ceil_eq_iff (show m / 2 + 1 â‰  0 by omega)]
    have h2 : m / 2 + 1 - 1 = m / 2 := by omega
    rcases Nat.even_or_odd' m with âŸ¨s, hs | hsâŸ©
    Â· have h : m / 2 = s := by omega
      have hq : (m : â„š) = 2 * s := by exact_mod_cast hs
      rw [h2, h]
      push_cast
      constructor <;> linarith
    Â· have h : m / 2 = s := by omega
      have hq : (m : â„š) = 2 * s + 1 := by exact_mod_cast hs
      rw [h2, h]
      push_cast
      constructor <;> linarith
  simp only [putnam_2023_b6_solution]
  rw [hceil]
  generalize m / 2 = a
  push_cast
  ring

theorem putnam_2023_b6
    (n : â„•)
    (S : Matrix (Fin n) (Fin n) â„¤)
    (npos : n > 0)
    (hS : âˆ€ i j : Fin n, S i j = âˆ‘' a : â„•, âˆ‘' b : â„•, if a * (i.1 + 1) + b * (j.1 + 1) = (n : â„¤) then 1 else 0)
    : S.det = putnam_2023_b6_solution n := by
  have hS' : S = cntMat n := by
    ext i j
    rw [hS i j]
    exact tsum_eq_cnt n i j
  rw [hS', cnt_factor n npos (uVec n) (divMat_mulVec_uVec n),
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_divMat,
    det_qMat n npos, one_mul, mul_one]

#print axioms putnam_2023_b6
