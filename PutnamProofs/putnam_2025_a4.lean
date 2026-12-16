import Mathlib

-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2025_a4_solution : ℕ := 3

/--
Find the minimal value of $k$ such that there exist $k$-by-$k$ real matrices
$A_1, \ldots, A_{2025}$ with the property that $A_i A_j = A_j A_i$ if and only if
$|i - j| \in \{0, 1, 2024\}$.
-/
lemma matrix_comm_of_le_one {k : ℕ} (hk : k ≤ 1) (M N : Matrix (Fin k) (Fin k) ℝ) :
    M * N = N * M := by
  have : Subsingleton (Fin k) := Fin.subsingleton_iff_le_one.mpr hk
  ext i j
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  obtain rfl : j = i := Subsingleton.elim _ _
  obtain rfl : l = j := Subsingleton.elim _ _
  exact mul_comm _ _

lemma comm_trans_fin2 (A B C D : Matrix (Fin 2) (Fin 2) ℝ)
    (hAB : A * B = B * A) (hBC : B * C = C * B) (hBD : B * D ≠ D * B) :
    A * C = C * A := by
  have e : ∀ X Y : Matrix (Fin 2) (Fin 2) ℝ, X * Y = Y * X ↔
      (X 0 1 * Y 1 0 = Y 0 1 * X 1 0 ∧
       Y 0 1 * (X 0 0 - X 1 1) = X 0 1 * (Y 0 0 - Y 1 1) ∧
       X 1 0 * (Y 0 0 - Y 1 1) = Y 1 0 * (X 0 0 - X 1 1)) := by
    intro X Y
    constructor
    · intro h
      have h00 := congrFun (congrFun h 0) 0
      have h01 := congrFun (congrFun h 0) 1
      have h10 := congrFun (congrFun h 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10
      exact ⟨by linear_combination h00, by linear_combination h01, by linear_combination h10⟩
    · rintro ⟨h1, h2, h3⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination h1
      · linear_combination h2
      · linear_combination h3
      · linear_combination -h1
  obtain ⟨a1, a2, a3⟩ := (e A B).1 hAB
  obtain ⟨c1, c2, c3⟩ := (e B C).1 hBC
  rw [e]
  by_cases hb : B 0 1 = 0
  · by_cases hc : B 1 0 = 0
    · by_cases ht : B 0 0 - B 1 1 = 0
      · exfalso
        apply hBD
        rw [e]
        refine ⟨?_, ?_, ?_⟩
        · simp [hb, hc]
        · simp [hb, ht]
        · simp [hc, ht]
      · have g1 : A 0 1 * C 1 0 = C 0 1 * A 1 0 := by
          apply mul_left_cancel₀ ht
          linear_combination (A 0 0 - A 1 1) * c1 - C 1 0 * a2 - C 0 1 * a3
        refine ⟨g1, ?_, ?_⟩
        · apply mul_left_cancel₀ ht
          linear_combination (A 0 0 - A 1 1) * c2 + (C 0 0 - C 1 1) * a2
        · apply mul_left_cancel₀ ht
          linear_combination (C 0 0 - C 1 1) * a3 + (A 0 0 - A 1 1) * c3
    · have g1 : A 0 1 * C 1 0 = C 0 1 * A 1 0 := by
        apply mul_left_cancel₀ hc
        linear_combination C 1 0 * a1 + A 1 0 * c1
      refine ⟨g1, ?_, ?_⟩
      · apply mul_left_cancel₀ hc
        linear_combination -(C 0 1) * a3 - A 0 1 * c3 - (B 0 0 - B 1 1) * g1
      · apply mul_left_cancel₀ hc
        linear_combination A 1 0 * c3 + C 1 0 * a3
  · have g1 : A 0 1 * C 1 0 = C 0 1 * A 1 0 := by
      apply mul_left_cancel₀ hb
      linear_combination A 0 1 * c1 + C 0 1 * a1
    refine ⟨g1, ?_, ?_⟩
    · apply mul_left_cancel₀ hb
      linear_combination C 0 1 * a2 + A 0 1 * c2
    · apply mul_left_cancel₀ hb
      linear_combination -(A 1 0) * c2 - C 1 0 * a2 - (B 0 0 - B 1 1) * g1

lemma exists_three : ∃ A : Fin 2025 → Matrix (Fin 3) (Fin 3) ℝ,
    ∀ i j : Fin 2025, i ≤ j →
      (A i * A j = A j * A i ↔ j.val - i.val ∈ ({0, 1, 2024} : Set ℕ)) := by
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 2 * Real.pi * 1012 / 2025 := ⟨_, rfl⟩
  have hπ := Real.pi_pos
  have h2π : 2 * Real.pi / 2025 ≠ 0 := by positivity
  have hcos : Real.cos α < 0 := by
    apply Real.cos_neg_of_pi_div_two_lt_of_lt <;> rw [hα] <;> linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.sqrt (-Real.cos α) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact Real.sqrt_pos.mpr (by linarith)
  have hc2 : c * c = -Real.cos α := by
    rw [hc]; exact Real.mul_self_sqrt (by linarith)
  have hmul : ∀ (u w : Fin 3 → ℝ) (a b : Fin 3),
      (Matrix.vecMulVec u u * Matrix.vecMulVec w w) a b
        = (u 0 * w 0 + u 1 * w 1 + u 2 * w 2) * (u a * w b) := by
    intro u w a b
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMulVec_apply]
    ring
  let v : Fin 2025 → Fin 3 → ℝ :=
    fun i => ![Real.cos (i.val * α), Real.sin (i.val * α), c]
  refine ⟨fun i => Matrix.vecMulVec (v i) (v i), fun i j hij => ?_⟩
  have hij' : i.val ≤ j.val := hij
  have hj := j.isLt
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = j.val - i.val := ⟨_, rfl⟩
  rw [← hd]
  have hd' : d ≤ 2024 := by omega
  have hdr : (d:ℝ) = (j.val:ℝ) - i.val := by rw [hd, Nat.cast_sub hij']
  have hda : (d:ℝ) * α = j.val * α - i.val * α := by rw [hdr]; ring
  have hip : v i 0 * v j 0 + v i 1 * v j 1 + v i 2 * v j 2
      = Real.cos (d * α) - Real.cos α := by
    change Real.cos (i.val * α) * Real.cos (j.val * α)
      + Real.sin (i.val * α) * Real.sin (j.val * α) + c * c = _
    rw [hda, Real.cos_sub, hc2]
    ring
  have hip' : v j 0 * v i 0 + v j 1 * v i 1 + v j 2 * v i 2
      = Real.cos (d * α) - Real.cos α := by
    rw [← hip]; ring
  have hzero : Real.cos (d * α) - Real.cos α = 0 ↔ d = 1 ∨ d = 2024 := by
    constructor
    · intro h
      rw [sub_eq_zero, Real.cos_eq_cos_iff] at h
      obtain ⟨k, h | h⟩ := h
      · have h1 : (1012:ℝ) = 2025 * k + 1012 * d := by
          apply mul_left_cancel₀ h2π
          rw [hα] at h
          linear_combination h
        have h2 : (1012:ℤ) = 2025 * k + 1012 * d := by exact_mod_cast h1
        omega
      · have h1 : (1012:ℝ) = 2025 * k - 1012 * d := by
          apply mul_left_cancel₀ h2π
          rw [hα] at h
          linear_combination h
        have h2 : (1012:ℤ) = 2025 * k - 1012 * d := by exact_mod_cast h1
        omega
    · rintro (h | h)
      · subst h; simp
      · subst h
        have : ((2024:ℕ):ℝ) * α = ((1012:ℕ):ℝ) * (2 * Real.pi) - α := by
          rw [hα]; push_cast; ring
        rw [this, Real.cos_nat_mul_two_pi_sub, sub_self]
  have hone : Real.cos (d * α) = 1 → d = 0 := by
    intro h
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp h
    have h1 : (k:ℝ) * 2025 = d * 1012 := by
      apply mul_left_cancel₀ h2π
      rw [hα] at hk
      linear_combination hk
    have h2 : k * 2025 = (d:ℤ) * 1012 := by exact_mod_cast h1
    omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have h' : Matrix.vecMulVec (v i) (v i) * Matrix.vecMulVec (v j) (v j)
      = Matrix.vecMulVec (v j) (v j) * Matrix.vecMulVec (v i) (v i) := h
    by_cases hz : Real.cos (d * α) - Real.cos α = 0
    · exact Or.inr (hzero.mp hz)
    · left
      have hab : ∀ a b, v i a * v j b = v j a * v i b := by
        intro a b
        have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M a b) h'
        simp only [hmul] at this
        rw [hip, hip'] at this
        exact mul_left_cancel₀ hz this
      have e0 : Real.cos (i.val * α) = Real.cos (j.val * α) :=
        mul_right_cancel₀ hc0.ne' (hab 0 2)
      have e1 : Real.sin (i.val * α) = Real.sin (j.val * α) :=
        mul_right_cancel₀ hc0.ne' (hab 1 2)
      apply hone
      rw [hda, Real.cos_sub, e0, e1]
      nlinarith [Real.sin_sq_add_cos_sq ((j.val:ℝ) * α)]
  · intro h
    change Matrix.vecMulVec (v i) (v i) * Matrix.vecMulVec (v j) (v j)
      = Matrix.vecMulVec (v j) (v j) * Matrix.vecMulVec (v i) (v i)
    rcases h with h | h
    · have : i = j := Fin.ext (by omega)
      subst this
      rfl
    · ext a b
      rw [hmul, hmul, hip, hip', hzero.mpr h, zero_mul, zero_mul]

theorem putnam_2025_a4 :
  IsLeast {k : ℕ | ∃ A : Fin 2025 → Matrix (Fin k) (Fin k) ℝ,
    ∀ i j : Fin 2025, i ≤ j →
      (A i * A j = A j * A i ↔ j.val - i.val ∈ ({0, 1, 2024} : Set ℕ))}
  putnam_2025_a4_solution := by
  constructor
  · exact exists_three
  · rintro k ⟨A, hA⟩
    by_contra hk
    push_neg at hk
    change k < 3 at hk
    have hn02 : A 0 * A 2 ≠ A 2 * A 0 := by
      intro h
      have := (hA 0 2 (by decide)).mp h
      change (2 - 0 : ℕ) ∈ ({0, 1, 2024} : Set ℕ) at this
      simp at this
    have hn13 : A 1 * A 3 ≠ A 3 * A 1 := by
      intro h
      have := (hA 1 3 (by decide)).mp h
      change (3 - 1 : ℕ) ∈ ({0, 1, 2024} : Set ℕ) at this
      simp at this
    have h01 : A 0 * A 1 = A 1 * A 0 :=
      (hA 0 1 (by decide)).mpr (by
        change (1 - 0 : ℕ) ∈ ({0, 1, 2024} : Set ℕ)
        simp)
    have h12 : A 1 * A 2 = A 2 * A 1 :=
      (hA 1 2 (by decide)).mpr (by
        change (2 - 1 : ℕ) ∈ ({0, 1, 2024} : Set ℕ)
        simp)
    rcases (by omega : k ≤ 1 ∨ k = 2) with h | rfl
    · exact hn02 (matrix_comm_of_le_one h _ _)
    · exact hn02 (comm_trans_fin2 (A 0) (A 1) (A 2) (A 3) h01 h12 hn13)

#print axioms putnam_2025_a4
