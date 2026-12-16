import Mathlib

-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2025_a4_solution : â„• := 3

/--
Find the minimal value of $k$ such that there exist $k$-by-$k$ real matrices
$A_1, \ldots, A_{2025}$ with the property that $A_i A_j = A_j A_i$ if and only if
$|i - j| \in \{0, 1, 2024\}$.
-/
lemma matrix_comm_of_le_one {k : â„•} (hk : k â‰¤ 1) (M N : Matrix (Fin k) (Fin k) â„) :
    M * N = N * M := by
  have : Subsingleton (Fin k) := Fin.subsingleton_iff_le_one.mpr hk
  ext i j
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  obtain rfl : j = i := Subsingleton.elim _ _
  obtain rfl : l = j := Subsingleton.elim _ _
  exact mul_comm _ _

lemma comm_trans_fin2 (A B C D : Matrix (Fin 2) (Fin 2) â„)
    (hAB : A * B = B * A) (hBC : B * C = C * B) (hBD : B * D â‰  D * B) :
    A * C = C * A := by
  have e : âˆ€ X Y : Matrix (Fin 2) (Fin 2) â„, X * Y = Y * X â†”
      (X 0 1 * Y 1 0 = Y 0 1 * X 1 0 âˆ§
       Y 0 1 * (X 0 0 - X 1 1) = X 0 1 * (Y 0 0 - Y 1 1) âˆ§
       X 1 0 * (Y 0 0 - Y 1 1) = Y 1 0 * (X 0 0 - X 1 1)) := by
    intro X Y
    constructor
    Â· intro h
      have h00 := congrFun (congrFun h 0) 0
      have h01 := congrFun (congrFun h 0) 1
      have h10 := congrFun (congrFun h 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10
      exact âŸ¨by linear_combination h00, by linear_combination h01, by linear_combination h10âŸ©
    Â· rintro âŸ¨h1, h2, h3âŸ©
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two]
      Â· linear_combination h1
      Â· linear_combination h2
      Â· linear_combination h3
      Â· linear_combination -h1
  obtain âŸ¨a1, a2, a3âŸ© := (e A B).1 hAB
  obtain âŸ¨c1, c2, c3âŸ© := (e B C).1 hBC
  rw [e]
  by_cases hb : B 0 1 = 0
  Â· by_cases hc : B 1 0 = 0
    Â· by_cases ht : B 0 0 - B 1 1 = 0
      Â· exfalso
        apply hBD
        rw [e]
        refine âŸ¨?_, ?_, ?_âŸ©
        Â· simp [hb, hc]
        Â· simp [hb, ht]
        Â· simp [hc, ht]
      Â· have g1 : A 0 1 * C 1 0 = C 0 1 * A 1 0 := by
          apply mul_left_cancelâ‚€ ht
          linear_combination (A 0 0 - A 1 1) * c1 - C 1 0 * a2 - C 0 1 * a3
        refine âŸ¨g1, ?_, ?_âŸ©
        Â· apply mul_left_cancelâ‚€ ht
          linear_combination (A 0 0 - A 1 1) * c2 + (C 0 0 - C 1 1) * a2
        Â· apply mul_left_cancelâ‚€ ht
          linear_combination (C 0 0 - C 1 1) * a3 + (A 0 0 - A 1 1) * c3
    Â· have g1 : A 0 1 * C 1 0 = C 0 1 * A 1 0 := by
        apply mul_left_cancelâ‚€ hc
        linear_combination C 1 0 * a1 + A 1 0 * c1
      refine âŸ¨g1, ?_, ?_âŸ©
      Â· apply mul_left_cancelâ‚€ hc
        linear_combination -(C 0 1) * a3 - A 0 1 * c3 - (B 0 0 - B 1 1) * g1
      Â· apply mul_left_cancelâ‚€ hc
        linear_combination A 1 0 * c3 + C 1 0 * a3
  Â· have g1 : A 0 1 * C 1 0 = C 0 1 * A 1 0 := by
      apply mul_left_cancelâ‚€ hb
      linear_combination A 0 1 * c1 + C 0 1 * a1
    refine âŸ¨g1, ?_, ?_âŸ©
    Â· apply mul_left_cancelâ‚€ hb
      linear_combination C 0 1 * a2 + A 0 1 * c2
    Â· apply mul_left_cancelâ‚€ hb
      linear_combination -(A 1 0) * c2 - C 1 0 * a2 - (B 0 0 - B 1 1) * g1

lemma exists_three : âˆƒ A : Fin 2025 â†’ Matrix (Fin 3) (Fin 3) â„,
    âˆ€ i j : Fin 2025, i â‰¤ j â†’
      (A i * A j = A j * A i â†” j.val - i.val âˆˆ ({0, 1, 2024} : Set â„•)) := by
  obtain âŸ¨Î±, hÎ±âŸ© : âˆƒ Î± : â„, Î± = 2 * Real.pi * 1012 / 2025 := âŸ¨_, rflâŸ©
  have hÏ€ := Real.pi_pos
  have h2Ï€ : 2 * Real.pi / 2025 â‰  0 := by positivity
  have hcos : Real.cos Î± < 0 := by
    apply Real.cos_neg_of_pi_div_two_lt_of_lt <;> rw [hÎ±] <;> linarith
  obtain âŸ¨c, hcâŸ© : âˆƒ c : â„, c = Real.sqrt (-Real.cos Î±) := âŸ¨_, rflâŸ©
  have hc0 : 0 < c := by rw [hc]; exact Real.sqrt_pos.mpr (by linarith)
  have hc2 : c * c = -Real.cos Î± := by
    rw [hc]; exact Real.mul_self_sqrt (by linarith)
  have hmul : âˆ€ (u w : Fin 3 â†’ â„) (a b : Fin 3),
      (Matrix.vecMulVec u u * Matrix.vecMulVec w w) a b
        = (u 0 * w 0 + u 1 * w 1 + u 2 * w 2) * (u a * w b) := by
    intro u w a b
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMulVec_apply]
    ring
  let v : Fin 2025 â†’ Fin 3 â†’ â„ :=
    fun i => ![Real.cos (i.val * Î±), Real.sin (i.val * Î±), c]
  refine âŸ¨fun i => Matrix.vecMulVec (v i) (v i), fun i j hij => ?_âŸ©
  have hij' : i.val â‰¤ j.val := hij
  have hj := j.isLt
  obtain âŸ¨d, hdâŸ© : âˆƒ d : â„•, d = j.val - i.val := âŸ¨_, rflâŸ©
  rw [â† hd]
  have hd' : d â‰¤ 2024 := by omega
  have hdr : (d:â„) = (j.val:â„) - i.val := by rw [hd, Nat.cast_sub hij']
  have hda : (d:â„) * Î± = j.val * Î± - i.val * Î± := by rw [hdr]; ring
  have hip : v i 0 * v j 0 + v i 1 * v j 1 + v i 2 * v j 2
      = Real.cos (d * Î±) - Real.cos Î± := by
    change Real.cos (i.val * Î±) * Real.cos (j.val * Î±)
      + Real.sin (i.val * Î±) * Real.sin (j.val * Î±) + c * c = _
    rw [hda, Real.cos_sub, hc2]
    ring
  have hip' : v j 0 * v i 0 + v j 1 * v i 1 + v j 2 * v i 2
      = Real.cos (d * Î±) - Real.cos Î± := by
    rw [â† hip]; ring
  have hzero : Real.cos (d * Î±) - Real.cos Î± = 0 â†” d = 1 âˆ¨ d = 2024 := by
    constructor
    Â· intro h
      rw [sub_eq_zero, Real.cos_eq_cos_iff] at h
      obtain âŸ¨k, h | hâŸ© := h
      Â· have h1 : (1012:â„) = 2025 * k + 1012 * d := by
          apply mul_left_cancelâ‚€ h2Ï€
          rw [hÎ±] at h
          linear_combination h
        have h2 : (1012:â„¤) = 2025 * k + 1012 * d := by exact_mod_cast h1
        omega
      Â· have h1 : (1012:â„) = 2025 * k - 1012 * d := by
          apply mul_left_cancelâ‚€ h2Ï€
          rw [hÎ±] at h
          linear_combination h
        have h2 : (1012:â„¤) = 2025 * k - 1012 * d := by exact_mod_cast h1
        omega
    Â· rintro (h | h)
      Â· subst h; simp
      Â· subst h
        have : ((2024:â„•):â„) * Î± = ((1012:â„•):â„) * (2 * Real.pi) - Î± := by
          rw [hÎ±]; push_cast; ring
        rw [this, Real.cos_nat_mul_two_pi_sub, sub_self]
  have hone : Real.cos (d * Î±) = 1 â†’ d = 0 := by
    intro h
    obtain âŸ¨k, hkâŸ© := (Real.cos_eq_one_iff _).mp h
    have h1 : (k:â„) * 2025 = d * 1012 := by
      apply mul_left_cancelâ‚€ h2Ï€
      rw [hÎ±] at hk
      linear_combination hk
    have h2 : k * 2025 = (d:â„¤) * 1012 := by exact_mod_cast h1
    omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  Â· intro h
    have h' : Matrix.vecMulVec (v i) (v i) * Matrix.vecMulVec (v j) (v j)
      = Matrix.vecMulVec (v j) (v j) * Matrix.vecMulVec (v i) (v i) := h
    by_cases hz : Real.cos (d * Î±) - Real.cos Î± = 0
    Â· exact Or.inr (hzero.mp hz)
    Â· left
      have hab : âˆ€ a b, v i a * v j b = v j a * v i b := by
        intro a b
        have := congrArg (fun M : Matrix (Fin 3) (Fin 3) â„ => M a b) h'
        simp only [hmul] at this
        rw [hip, hip'] at this
        exact mul_left_cancelâ‚€ hz this
      have e0 : Real.cos (i.val * Î±) = Real.cos (j.val * Î±) :=
        mul_right_cancelâ‚€ hc0.ne' (hab 0 2)
      have e1 : Real.sin (i.val * Î±) = Real.sin (j.val * Î±) :=
        mul_right_cancelâ‚€ hc0.ne' (hab 1 2)
      apply hone
      rw [hda, Real.cos_sub, e0, e1]
      nlinarith [Real.sin_sq_add_cos_sq ((j.val:â„) * Î±)]
  Â· intro h
    change Matrix.vecMulVec (v i) (v i) * Matrix.vecMulVec (v j) (v j)
      = Matrix.vecMulVec (v j) (v j) * Matrix.vecMulVec (v i) (v i)
    rcases h with h | h
    Â· have : i = j := Fin.ext (by omega)
      subst this
      rfl
    Â· ext a b
      rw [hmul, hmul, hip, hip', hzero.mpr h, zero_mul, zero_mul]

theorem putnam_2025_a4 :
  IsLeast {k : â„• | âˆƒ A : Fin 2025 â†’ Matrix (Fin k) (Fin k) â„,
    âˆ€ i j : Fin 2025, i â‰¤ j â†’
      (A i * A j = A j * A i â†” j.val - i.val âˆˆ ({0, 1, 2024} : Set â„•))}
  putnam_2025_a4_solution := by
  constructor
  Â· exact exists_three
  Â· rintro k âŸ¨A, hAâŸ©
    by_contra hk
    push_neg at hk
    change k < 3 at hk
    have hn02 : A 0 * A 2 â‰  A 2 * A 0 := by
      intro h
      have := (hA 0 2 (by decide)).mp h
      change (2 - 0 : â„•) âˆˆ ({0, 1, 2024} : Set â„•) at this
      simp at this
    have hn13 : A 1 * A 3 â‰  A 3 * A 1 := by
      intro h
      have := (hA 1 3 (by decide)).mp h
      change (3 - 1 : â„•) âˆˆ ({0, 1, 2024} : Set â„•) at this
      simp at this
    have h01 : A 0 * A 1 = A 1 * A 0 :=
      (hA 0 1 (by decide)).mpr (by
        change (1 - 0 : â„•) âˆˆ ({0, 1, 2024} : Set â„•)
        simp)
    have h12 : A 1 * A 2 = A 2 * A 1 :=
      (hA 1 2 (by decide)).mpr (by
        change (2 - 1 : â„•) âˆˆ ({0, 1, 2024} : Set â„•)
        simp)
    rcases (by omega : k â‰¤ 1 âˆ¨ k = 2) with h | rfl
    Â· exact hn02 (matrix_comm_of_le_one h _ _)
    Â· exact hn02 (comm_trans_fin2 (A 0) (A 1) (A 2) (A 3) h01 h12 hn13)

#print axioms putnam_2025_a4
