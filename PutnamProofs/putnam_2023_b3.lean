import Mathlib

open ProbabilityTheory Set

-- The answer below is PutnamBench's reference answer, given to the prover.
noncomputable abbrev putnam_2023_b3_solution : ℕ → ℝ := (fun n : ℕ ↦ (2 * (n : ℝ) + 2) / 3)
/--
A sequence $y_1, y_2, \ldots, y_k$ of real numbers is called zigzag if $k = 1$, or if $y_2 - y_1, y_3 - y_2, \ldots, y_k - y_{k-1}$ are nonzero and alternate in sign. Let $X_1, X_2,\ldots, X_n$ be chosen independently from the uniform distribution on $[0,1]$. Let $a(X_1, X_2, \ldots, X_n)$ be the largest value of $k$ for which there exists an increasing sequence of integers $i_1, i_2, \ldots, i_k$ such that $X_{i_1}, X_{i_2}, \ldots, X_{i_k}$ is zigzag. Find the expected value of $a(X_1, X_2, \ldots, X_n)$ for $n \ge 2$.
-/
lemma ae_injective_vals (n : ℕ) :
    ∀ᵐ x : Fin n → Icc (0 : ℝ) 1, Function.Injective x := by
  have hatom : ∀ a : Icc (0:ℝ) 1, MeasureTheory.volume ({a} : Set (Icc (0:ℝ) 1)) = 0 := by
    intro a
    rw [volume_set_coe_def, comap_subtype_coe_apply measurableSet_Icc, image_singleton,
      Real.volume_singleton]
  have hprob : MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (Icc (0:ℝ) 1)) := ⟨by
    rw [volume_set_coe_def, comap_subtype_coe_apply measurableSet_Icc, image_univ,
      Subtype.range_coe, Real.volume_Icc]
    norm_num⟩
  have hms : MeasurableSet {p : Icc (0:ℝ) 1 × Icc (0:ℝ) 1 | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hd : ((MeasureTheory.volume : MeasureTheory.Measure (Icc (0:ℝ) 1)).prod
      (MeasureTheory.volume : MeasureTheory.Measure (Icc (0:ℝ) 1)))
      {p : Icc (0:ℝ) 1 × Icc (0:ℝ) 1 | p.1 = p.2} = 0 := by
    rw [MeasureTheory.Measure.prod_apply hms]
    have : ∀ a : Icc (0:ℝ) 1,
        Prod.mk a ⁻¹' {p : Icc (0:ℝ) 1 × Icc (0:ℝ) 1 | p.1 = p.2} = {a} := by
      intro a
      ext b
      simp [eq_comm]
    simp [this, hatom]
  have key : ∀ᵐ x : Fin n → Icc (0 : ℝ) 1, ∀ i j, i ≠ j → x i ≠ x j := by
    rw [MeasureTheory.ae_all_iff]
    intro i
    rw [MeasureTheory.ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall (fun x h => absurd hij h)
    · have hI : IndepFun (fun x : Fin n → Icc (0:ℝ) 1 => x i) (fun x => x j)
          (MeasureTheory.Measure.pi fun _ => MeasureTheory.volume) :=
        (iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)).indepFun hij
      have hm := (indepFun_iff_map_prod_eq_prod_map_map
        (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).1 hI
      rw [(MeasureTheory.measurePreserving_eval _ i).map_eq,
        (MeasureTheory.measurePreserving_eval _ j).map_eq] at hm
      rw [MeasureTheory.volume_pi, MeasureTheory.ae_iff]
      have hset : {x : Fin n → Icc (0:ℝ) 1 | ¬ (i ≠ j → x i ≠ x j)}
          = (fun x : Fin n → Icc (0:ℝ) 1 => (x i, x j)) ⁻¹'
            {p : Icc (0:ℝ) 1 × Icc (0:ℝ) 1 | p.1 = p.2} := by
        ext x
        simp [hij]
      rw [hset, ← MeasureTheory.Measure.map_apply (by fun_prop) hms, hm, hd]
  filter_upwards [key] with x hx i j h
  by_contra hne
  exact hx i j hne h
noncomputable def zext {n : ℕ} (y : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : j < n then y ⟨j, h⟩ else 0

-- Number of interior indices `j ∈ (0, n-1)` at which `y` has a strict local extremum.
noncomputable def turnCount (n : ℕ) (y : Fin n → ℝ) : ℝ :=
  ∑ j ∈ Finset.Ioo 0 (n - 1),
    if (zext y (j - 1) < zext y j ↔ zext y (j + 1) < zext y j) then (1 : ℝ) else 0

-- Combinatorial core: for distinct values, the max zigzag length is 2 + number of turns.
lemma zext_lt {n : ℕ} (y : Fin n → ℝ) {j : ℕ} (h : j < n) : zext y j = y ⟨j, h⟩ := by
  simp [zext, h]

lemma run_lemma (n : ℕ) (z : ℕ → ℝ) (hz : ∀ u v, u < n → v < n → z u = z v → u = v)
    (a b : ℕ) (hab : a < b) (hb : b < n)
    (hno : ∀ j, a < j → j < b → ¬ (z (j-1) < z j ↔ z (j+1) < z j)) :
    (z a < z b ↔ z a < z (a+1)) ∧ (z a < z b ↔ z (b-1) < z b) := by
  have hne : ∀ j, j + 1 < n → z j ≠ z (j+1) := by
    intro j hj h
    have := hz j (j+1) (by omega) hj h
    omega
  have h : ∀ j, a ≤ j → j < b → (z j < z (j+1) ↔ z a < z (a+1)) := by
    intro j haj
    induction j, haj using Nat.le_induction with
    | base => intro _; rfl
    | succ j haj ih =>
      intro hjb
      have ih' := ih (by omega)
      have h1 := hno (j+1) (by omega) hjb
      rw [Nat.add_sub_cancel] at h1
      have h2 := hne (j+1) (by omega)
      refine Iff.trans ?_ ih'
      rcases lt_or_gt_of_ne h2 with h3 | h3
      · have h4 : ¬ z (j+1+1) < z (j+1) := not_lt.mpr h3.le
        have h5 : z j < z (j+1) := by
          by_contra hc
          exact h1 (iff_of_false hc h4)
        exact iff_of_true h3 h5
      · have h4 : ¬ z (j+1) < z (j+1+1) := not_lt.mpr h3.le
        have h5 : ¬ z j < z (j+1) := fun hc => h1 (iff_of_true hc h3)
        exact iff_of_false h4 h5
  have key : z a < z b ↔ z a < z (a+1) := by
    by_cases hP : z a < z (a+1)
    · have : ∀ j, a + 1 ≤ j → j ≤ b → z a < z j := by
        intro j haj
        induction j, haj using Nat.le_induction with
        | base => intro _; exact hP
        | succ j haj ih =>
          intro hjb
          exact (ih (by omega)).trans ((h j (by omega) (by omega)).mpr hP)
      exact iff_of_true (this b (by omega) le_rfl) hP
    · have : ∀ j, a + 1 ≤ j → j ≤ b → z j < z a := by
        intro j haj
        induction j, haj using Nat.le_induction with
        | base => intro _; exact lt_of_le_of_ne (not_lt.mp hP) (hne a (by omega)).symm
        | succ j haj ih =>
          intro hjb
          have h1 : ¬ z j < z (j+1) := fun c => hP ((h j (by omega) (by omega)).mp c)
          have h2 := lt_of_le_of_ne (not_lt.mp h1) (hne j (by omega)).symm
          exact h2.trans (ih (by omega))
      exact iff_of_false (not_lt.mpr (this b (by omega) le_rfl).le) hP
  refine ⟨key, ?_⟩
  have := h (b-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at this
  exact key.trans this.symm

lemma zz_iff (IsZigZag : {k : ℕ} → (Fin k → ℝ) → Prop)
    (IsZigZag_def : ∀ (k : ℕ) [NeZero k] (y : Fin k → ℝ),
      IsZigZag y ↔ k = 1 ∨ ((∀ i : Fin k, i + 1 < k → y (i + 1) ≠ y i)) ∧
        (∀ i : Fin k, i + 2 < k → (y (i + 2) < y (i + 1) ↔ y i < y (i + 1))))
    (k : ℕ) (hk : 2 ≤ k) (y : Fin k → ℝ) (w : ℕ → ℝ)
    (hw : ∀ t (h : t < k), y ⟨t, h⟩ = w t) :
    IsZigZag y ↔ (∀ t, t+1<k → w (t+1) ≠ w t) ∧
      (∀ t, t+2<k → (w (t+2) < w (t+1) ↔ w t < w (t+1))) := by
  haveI : NeZero k := ⟨by omega⟩
  have hadd1 : ∀ (i : Fin k) (h : i.val + 1 < k), i + 1 = ⟨i.val+1, h⟩ := by
    intro i h
    apply Fin.ext
    first
      | (rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]; exact Nat.mod_eq_of_lt h)
      | simp [Fin.val_add, Nat.mod_eq_of_lt h]
  have h2eq : (2 : Fin k) = 1 + 1 := by
    first
      | exact Fin.ext (Nat.add_mod 1 1 k)
      | exact one_add_one_eq_two.symm
  have hadd2 : ∀ (i : Fin k) (h : i.val + 2 < k), i + 2 = ⟨i.val+2, h⟩ := by
    intro i h
    rw [h2eq, ← add_assoc, hadd1 i (by omega), hadd1 ⟨i.val+1, by omega⟩ h]
  have e : ∀ j : Fin k, y j = w j.val := fun j => hw _ j.isLt
  rw [IsZigZag_def k y]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · omega
    · refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · have := h1 ⟨t, by omega⟩ ht
        rw [hadd1 ⟨t, by omega⟩ ht, e, e] at this
        exact this
      · have := h2 ⟨t, by omega⟩ ht
        rw [hadd1 ⟨t, by omega⟩ (show t + 1 < k by omega), hadd2 ⟨t, by omega⟩ ht,
          e, e, e] at this
        exact this
  · rintro ⟨h1, h2⟩
    right
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [hadd1 i hi, e, e]
      exact h1 _ hi
    · rw [hadd1 i (by omega), hadd2 i hi, e, e, e]
      exact h2 _ hi

lemma zigzag_max
    (IsZigZag : {k : ℕ} → (Fin k → ℝ) → Prop)
    (IsZigZag_def : ∀ (k : ℕ) [NeZero k] (y : Fin k → ℝ),
      IsZigZag y ↔ k = 1 ∨ ((∀ i : Fin k, i + 1 < k → y (i + 1) ≠ y i)) ∧
        (∀ i : Fin k, i + 2 < k → (y (i + 2) < y (i + 1) ↔ y i < y (i + 1))))
    (n : ℕ) (hn : 2 ≤ n) (x : Fin n → Icc (0 : ℝ) 1) (hx : Function.Injective x)
    (m : ℕ) (hm : IsGreatest {k | ∃ i : Fin k ↪o Fin n, IsZigZag ((↑) ∘ x ∘ i)} m) :
    (m : ℝ) = 2 + turnCount n (fun i => (x i : ℝ)) := by
  classical
  have hzv : ∀ u (h : u < n), zext (fun i => (x i : ℝ)) u = (x ⟨u, h⟩ : ℝ) :=
    fun u h => zext_lt _ h
  have hz : ∀ u v, u < n → v < n →
      zext (fun i => (x i : ℝ)) u = zext (fun i => (x i : ℝ)) v → u = v := by
    intro u v hu hv h
    rw [hzv u hu, hzv v hv] at h
    have := hx (Subtype.ext h)
    exact congrArg Fin.val this
  unfold turnCount
  generalize zext (fun i => (x i : ℝ)) = z at hzv hz ⊢
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, ∀ j, j ∈ U ↔
      (0 < j ∧ j < n-1) ∧ (z (j - 1) < z j ↔ z (j + 1) < z j) :=
    ⟨(Finset.Ioo 0 (n-1)).filter (fun j => (z (j - 1) < z j ↔ z (j + 1) < z j)),
      fun j => by rw [Finset.mem_filter, Finset.mem_Ioo]⟩
  have hsum : (∑ j ∈ Finset.Ioo 0 (n - 1),
      if (z (j - 1) < z j ↔ z (j + 1) < z j) then (1 : ℝ) else 0) = U.card := by
    rw [Finset.sum_boole]
    congr 2
    ext j
    rw [Finset.mem_filter, Finset.mem_Ioo, hU]
  rw [hsum]
  have core : ∀ a b c : ℕ, a < b → b < c → c < n → z b ≠ z a → z c ≠ z b →
      (z c < z b ↔ z a < z b) →
      ∃ j, a < j ∧ j < c ∧ j ∈ U ∧ (z (j-1) < z j ↔ z a < z b) := by
    intro a b c hab hbc hc h1 h2 h3
    have hne : ∀ u v, u < n → v < n → u ≠ v → z u ≠ z v :=
      fun u v hu hv h e => h (hz u v hu hv e)
    by_cases hd : z a < z b
    · have hcb := h3.mpr hd
      obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.Icc a c) z
        ⟨b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      rw [Finset.mem_Icc] at hj
      have hb := hmax b (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have ja : j ≠ a := by
        intro e; rw [e] at hb; linarith
      have jc : j ≠ c := by
        intro e; rw [e] at hb; linarith
      have l1 : z (j-1) < z j := lt_of_le_of_ne
        (hmax _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (hne _ _ (by omega) (by omega) (by omega))
      have l2 : z (j+1) < z j := lt_of_le_of_ne
        (hmax _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (hne _ _ (by omega) (by omega) (by omega))
      exact ⟨j, by omega, by omega, (hU j).mpr ⟨⟨by omega, by omega⟩, iff_of_true l1 l2⟩,
        iff_of_true l1 hd⟩
    · have hba : z b < z a := lt_of_le_of_ne (not_lt.mp hd) h1
      have hbc' : z b < z c := lt_of_le_of_ne (not_lt.mp (fun h => hd (h3.mp h))) h2.symm
      obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.Icc a c) z
        ⟨b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      rw [Finset.mem_Icc] at hj
      have hb := hmin b (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have ja : j ≠ a := by
        intro e; rw [e] at hb; linarith
      have jc : j ≠ c := by
        intro e; rw [e] at hb; linarith
      have l1 : z j < z (j-1) := lt_of_le_of_ne
        (hmin _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (hne _ _ (by omega) (by omega) (by omega))
      have l2 : z j < z (j+1) := lt_of_le_of_ne
        (hmin _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (hne _ _ (by omega) (by omega) (by omega))
      exact ⟨j, by omega, by omega, (hU j).mpr ⟨⟨by omega, by omega⟩,
        iff_of_false (not_lt.mpr l1.le) (not_lt.mpr l2.le)⟩,
        iff_of_false (not_lt.mpr l1.le) hd⟩
  have upper : ∀ k, k ∈ {k | ∃ i : Fin k ↪o Fin n, IsZigZag ((↑) ∘ x ∘ i)} →
      k ≤ 2 + U.card := by
    rintro k ⟨i, hi⟩
    by_cases hk : k ≤ 2
    · omega
    obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, ∀ t (h : t < k), p t = (i ⟨t, h⟩).val :=
      ⟨fun t => if h : t < k then (i ⟨t,h⟩).val else 0, fun t h => dif_pos h⟩
    have hpn : ∀ t, t < k → p t < n := fun t h => by
      rw [hp t h]; exact (i ⟨t,h⟩).isLt
    have hpm : ∀ s t, s < t → t < k → p s < p t := by
      intro s t hst ht
      rw [hp s (by omega), hp t ht]
      exact i.strictMono (show (⟨s, by omega⟩ : Fin k) < ⟨t, ht⟩ from hst)
    have hi' : (∀ t, t+1<k → z (p (t+1)) ≠ z (p t)) ∧ (∀ t, t+2<k →
        (z (p (t+2)) < z (p (t+1)) ↔ z (p t) < z (p (t+1)))) :=
      (zz_iff IsZigZag IsZigZag_def k (by omega) _ (fun t => z (p t))
        (by
          intro t h
          show (x (i ⟨t, h⟩) : ℝ) = z (p t)
          rw [hp t h]
          exact (hzv _ (i ⟨t,h⟩).isLt).symm)).mp hi
    obtain ⟨hne, halt⟩ := hi'
    have ex : ∀ t, ∃ j, t + 2 < k → p t < j ∧ j < p (t+2) ∧ j ∈ U ∧
        (z (j-1) < z j ↔ z (p t) < z (p (t+1))) := by
      intro t
      by_cases ht : t + 2 < k
      · obtain ⟨j, hj⟩ := core _ _ _ (hpm t (t+1) (by omega) (by omega))
          (hpm (t+1) (t+2) (by omega) ht) (hpn (t+2) ht) (hne t (by omega))
          (hne (t+1) ht) (halt t ht)
        exact ⟨j, fun _ => hj⟩
      · exact ⟨0, fun h => absurd h ht⟩
    choose f hf using ex
    have aux : ∀ s s', s < s' → s' < k - 2 → f s ≠ f s' := by
      intro s s' hss hs' e
      obtain ⟨a1, a2, a3, a4⟩ := hf s (by omega)
      obtain ⟨b1, b2, b3, b4⟩ := hf s' (by omega)
      by_cases hc : s' = s + 1
      · subst hc
        rw [e] at a4
        have hh : z (p s) < z (p (s+1)) ↔ z (p (s+1)) < z (p (s+1+1)) := a4.symm.trans b4
        have hal := halt s (by omega)
        have hn1 := hne (s+1) (by omega)
        rcases lt_or_gt_of_ne hn1 with hl | hl
        · have q1 := hh.mp (hal.mp hl)
          exact lt_asymm hl q1
        · have q1 := hal.mpr (hh.mpr hl)
          exact lt_asymm hl q1
      · have : p (s+2) ≤ p s' := by
          rcases Nat.lt_or_ge (s+2) s' with h | h
          · exact (hpm _ _ h (by omega)).le
          · have : s' = s+2 := by omega
            rw [this]
        omega
    have : (Finset.range (k-2)).card ≤ U.card := by
      apply Finset.card_le_card_of_injOn f
      · intro t ht
        have ht' : t < k - 2 := by simpa using ht
        exact (hf t (by omega)).2.2.1
      · intro t ht t' ht' e
        have h1 : t < k - 2 := by simpa using ht
        have h2 : t' < k - 2 := by simpa using ht'
        rcases lt_trichotomy t t' with h | h | h
        · exact absurd e (aux t t' h h2)
        · exact h
        · exact absurd e.symm (aux t' t h h1)
    rw [Finset.card_range] at this
    omega
  have lower : 2 + U.card ∈ {k | ∃ i : Fin k ↪o Fin n, IsZigZag ((↑) ∘ x ∘ i)} := by
    obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = insert 0 (insert (n-1) U) := ⟨_, rfl⟩
    have hUn : ∀ j ∈ U, 0 < j ∧ j < n-1 := fun j hj => ((hU j).mp hj).1
    have hcard : V.card = 2 + U.card := by
      have h1 : n-1 ∉ U := by
        intro h; have := hUn _ h; omega
      have h2 : 0 ∉ insert (n-1) U := by
        rw [Finset.mem_insert]
        rintro (h | h)
        · omega
        · have := hUn _ h; omega
      rw [hV, Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1]
      omega
    have hVn : ∀ v ∈ V, v < n := by
      intro v hv
      rw [hV, Finset.mem_insert, Finset.mem_insert] at hv
      rcases hv with h | h | h
      · omega
      · omega
      · have := hUn _ h; omega
    obtain ⟨e, he1, he2⟩ : ∃ e : Fin (2+U.card) ↪o ℕ, (∀ t, e t ∈ V) ∧
        (∀ v ∈ V, ∃ s, e s = v) :=
      ⟨V.orderEmbOfFin hcard, fun t => V.orderEmbOfFin_mem hcard t, fun v hv => by
        have : v ∈ Set.range (V.orderEmbOfFin hcard) := by
          rw [Finset.range_orderEmbOfFin]; exact hv
        exact this⟩
    rw [Set.mem_setOf_eq]
    refine ⟨OrderEmbedding.ofStrictMono (fun t => (⟨e t, hVn _ (he1 t)⟩ : Fin n))
      (fun s t h => e.strictMono h), ?_⟩
    obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, ∀ t (h : t < 2+U.card), p t = e ⟨t, h⟩ :=
      ⟨fun t => if h : t < 2+U.card then e ⟨t,h⟩ else 0, fun t h => dif_pos h⟩
    have hpV : ∀ t, t < 2+U.card → p t ∈ V := fun t h => by
      rw [hp t h]; exact he1 _
    have hpn : ∀ t, t < 2+U.card → p t < n := fun t h => hVn _ (hpV t h)
    have hpm : ∀ s t, s < t → t < 2+U.card → p s < p t := by
      intro s t hst ht
      rw [hp s (by omega), hp t ht]
      exact e.strictMono (show (⟨s, by omega⟩ : Fin (2+U.card)) < ⟨t, ht⟩ from hst)
    have hsurj : ∀ v ∈ V, ∃ s, s < 2+U.card ∧ p s = v := by
      intro v hv
      obtain ⟨s, hs⟩ := he2 v hv
      exact ⟨s.val, s.isLt, (hp _ s.isLt).trans hs⟩
    have hgap : ∀ t, t + 1 < 2+U.card → ∀ j, p t < j → j < p (t+1) →
        ¬ (z (j-1) < z j ↔ z (j+1) < z j) := by
      intro t ht j h1 h2 hT
      have := hpn (t+1) ht
      have hjU : j ∈ U := (hU j).mpr ⟨⟨by omega, by omega⟩, hT⟩
      have hjV : j ∈ V := by
        rw [hV]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hjU)
      obtain ⟨s, hs0, hs1⟩ := hsurj j hjV
      rcases Nat.lt_or_ge t s with h | h
      · rcases Nat.lt_or_ge (t+1) s with h' | h'
        · have := hpm _ _ h' hs0; omega
        · have : s = t+1 := by omega
          subst this; omega
      · rcases Nat.lt_or_ge s t with h' | h'
        · have := hpm _ _ h' (by omega); omega
        · have : s = t := by omega
          subst this; omega
    refine (zz_iff IsZigZag IsZigZag_def _ (by omega) _ (fun t => z (p t))
      (by
        intro t h
        show (x ⟨e ⟨t, h⟩, hVn _ (he1 _)⟩ : ℝ) = z (p t)
        rw [hp t h]
        exact (hzv _ (hVn _ (he1 _))).symm)).mpr ⟨?_, ?_⟩
    · intro t ht h
      have := hz _ _ (hpn _ ht) (hpn t (by omega)) h
      have := hpm t (t+1) (by omega) ht
      omega
    · intro t ht
      have hab := hpm t (t+1) (by omega) (by omega)
      have hbc := hpm (t+1) (t+2) (by omega) ht
      have hc := hpn (t+2) ht
      have hbU : p (t+1) ∈ U := by
        have := hpV (t+1) (by omega)
        rw [hV, Finset.mem_insert, Finset.mem_insert] at this
        rcases this with h | h | h
        · omega
        · omega
        · exact h
      have hT := ((hU _).mp hbU).2
      have r1 := run_lemma n z hz _ _ hab (by omega) (hgap t (by omega))
      have r2 := run_lemma n z hz _ _ hbc hc (hgap (t+1) ht)
      have n1 : z (p (t+2)) ≠ z (p (t+1)) := by
        intro h
        have := hz _ _ hc (by omega) h
        omega
      have e1 : z (p (t+2)) < z (p (t+1)) ↔ ¬ z (p (t+1)) < z (p (t+2)) :=
        ⟨fun h => lt_asymm h, fun h => lt_of_le_of_ne (not_lt.mp h) n1⟩
      have n2 : z (p (t+1) + 1) ≠ z (p (t+1)) := by
        intro h
        have := hz _ _ (by omega) (by omega) h
        omega
      have e2 : z (p (t+1)+1) < z (p (t+1)) ↔ ¬ z (p (t+1)) < z (p (t+1)+1) :=
        ⟨fun h => lt_asymm h, fun h => lt_of_le_of_ne (not_lt.mp h) n2⟩
      exact e1.trans ((not_congr r2.1).trans (e2.symm.trans (hT.symm.trans r1.2.symm)))
  have : m = 2 + U.card := le_antisymm (upper m hm.1) (hm.2 lower)
  simp [this]
lemma integral_turn_indicator (n j : ℕ) (hj0 : 0 < j) (hjn : j + 1 < n) :
    ∫ x : Fin n → Icc (0 : ℝ) 1,
      (if (zext (fun i => (x i : ℝ)) (j - 1) < zext (fun i => (x i : ℝ)) j ↔
            zext (fun i => (x i : ℝ)) (j + 1) < zext (fun i => (x i : ℝ)) j)
        then (1 : ℝ) else 0) = 2 / 3 := by
  classical
  have hprob : MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (Icc (0:ℝ) 1)) :=
    ⟨by rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]; simp⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin n, a = ⟨j - 1, by omega⟩ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin n, b = ⟨j, by omega⟩ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin n, c = ⟨j + 1, by omega⟩ := ⟨_, rfl⟩
  have hab : a ≠ b := by
    rw [ha, hb]; intro h; have := Fin.mk.inj h; omega
  have hac : a ≠ c := by
    rw [ha, hc]; intro h; have := Fin.mk.inj h; omega
  have hbc : b ≠ c := by
    rw [hb, hc]; intro h; have := Fin.mk.inj h; omega
  have za : ∀ x : Fin n → Icc (0 : ℝ) 1, zext (fun i => (x i : ℝ)) (j - 1) = (x a : ℝ) := by
    intro x; subst ha; unfold zext; rw [dif_pos (by omega)]
  have zb : ∀ x : Fin n → Icc (0 : ℝ) 1, zext (fun i => (x i : ℝ)) j = (x b : ℝ) := by
    intro x; subst hb; unfold zext; rw [dif_pos (by omega)]
  have zc : ∀ x : Fin n → Icc (0 : ℝ) 1, zext (fun i => (x i : ℝ)) (j + 1) = (x c : ℝ) := by
    intro x; subst hc; unfold zext; rw [dif_pos (by omega)]
  simp only [za, zb, zc]
  have hsym : ∀ (σ : Equiv.Perm (Fin n)) (F : (Fin n → Icc (0 : ℝ) 1) → ℝ),
      ∫ x : Fin n → Icc (0 : ℝ) 1, F (fun i => x (σ i))
        = ∫ x : Fin n → Icc (0 : ℝ) 1, F x := by
    intro σ F
    have mp := MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : Fin n => Icc (0:ℝ) 1) σ.symm
    have key : ∀ x : Fin n → Icc (0 : ℝ) 1,
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Icc (0:ℝ) 1) σ.symm) x
          = fun i => x (σ i) := by
      intro x; funext i
      obtain ⟨k, rfl⟩ : ∃ k, σ.symm k = i := ⟨σ i, by simp⟩
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
      all_goals simp
    have h := mp.integral_comp' F
    simp only [key] at h
    exact h
  have hm : ∀ i : Fin n, Measurable (fun x : Fin n → Icc (0 : ℝ) 1 => (x i : ℝ)) :=
    fun i => measurable_subtype_coe.comp (measurable_pi_apply i)
  have hint : ∀ (P : (Fin n → Icc (0 : ℝ) 1) → Prop) [DecidablePred P], MeasurableSet {x | P x} →
      MeasureTheory.Integrable (fun x => if P x then (1:ℝ) else 0) := by
    intro P _ hP
    exact MeasureTheory.Integrable.of_bound
      (Measurable.ite hP measurable_const measurable_const).aestronglyMeasurable 1
      (MeasureTheory.ae_of_all _ fun x => by split_ifs <;> simp)
  have hG : ∀ p q r : Fin n, MeasureTheory.Integrable (fun x : Fin n → Icc (0 : ℝ) 1 =>
      if (x q : ℝ) < x p ∧ (x r : ℝ) < x p then (1:ℝ) else 0) := fun p q r =>
    hint _ ((measurableSet_lt (hm q) (hm p)).inter (measurableSet_lt (hm r) (hm p)))
  have hH : ∀ p q r : Fin n, MeasureTheory.Integrable (fun x : Fin n → Icc (0 : ℝ) 1 =>
      if (x p : ℝ) < x q ∧ (x p : ℝ) < x r then (1:ℝ) else 0) := fun p q r =>
    hint _ ((measurableSet_lt (hm p) (hm q)).inter (measurableSet_lt (hm p) (hm r)))
  have rmax : ∀ p q r : ℝ, p ≠ q → p ≠ r → q ≠ r →
      (if q < p ∧ r < p then (1:ℝ) else 0) + (if p < q ∧ r < q then 1 else 0)
        + (if p < r ∧ q < r then 1 else 0) = 1 := by
    intro p q r h1 h2 h3
    rcases lt_or_gt_of_ne h1 with h1|h1 <;> rcases lt_or_gt_of_ne h2 with h2|h2 <;>
      rcases lt_or_gt_of_ne h3 with h3|h3 <;>
      first
        | (exfalso; linarith)
        | simp [h1, h2, h3, h1.not_gt, h2.not_gt, h3.not_gt]
  have rmin : ∀ p q r : ℝ, p ≠ q → p ≠ r → q ≠ r →
      (if p < q ∧ p < r then (1:ℝ) else 0) + (if q < p ∧ q < r then 1 else 0)
        + (if r < p ∧ r < q then 1 else 0) = 1 := by
    intro p q r h1 h2 h3
    rcases lt_or_gt_of_ne h1 with h1|h1 <;> rcases lt_or_gt_of_ne h2 with h2|h2 <;>
      rcases lt_or_gt_of_ne h3 with h3|h3 <;>
      first
        | (exfalso; linarith)
        | simp [h1, h2, h3, h1.not_gt, h2.not_gt, h3.not_gt]
  have rturn : ∀ p q r : ℝ, p ≠ q → p ≠ r → q ≠ r →
      (if (p < q ↔ r < q) then (1:ℝ) else 0) =
        (if p < q ∧ r < q then (1:ℝ) else 0) + (if q < p ∧ q < r then 1 else 0) := by
    intro p q r h1 h2 h3
    rcases lt_or_gt_of_ne h1 with h1|h1 <;> rcases lt_or_gt_of_ne h3 with h3|h3 <;>
      simp [h1, h3, h1.not_gt, h3.not_gt]
  have hne : ∀ x : Fin n → Icc (0 : ℝ) 1, Function.Injective x → ∀ p q : Fin n, p ≠ q →
      (x p : ℝ) ≠ (x q : ℝ) := fun x hx p q h e => h (hx (Subtype.ext e))
  have e1 := hsym (Equiv.swap a b)
    (fun x => if (x a : ℝ) < x b ∧ (x c : ℝ) < x b then (1:ℝ) else 0)
  have e2 := hsym (Equiv.swap b c)
    (fun x => if (x a : ℝ) < x b ∧ (x c : ℝ) < x b then (1:ℝ) else 0)
  have e3 := hsym (Equiv.swap a b)
    (fun x => if (x b : ℝ) < x a ∧ (x b : ℝ) < x c then (1:ℝ) else 0)
  have e4 := hsym (Equiv.swap b c)
    (fun x => if (x b : ℝ) < x a ∧ (x b : ℝ) < x c then (1:ℝ) else 0)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm] at e1 e3
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hab hac] at e2 e4
  have smax : ∫ x : Fin n → Icc (0 : ℝ) 1,
      ((if (x b : ℝ) < x a ∧ (x c : ℝ) < x a then (1:ℝ) else 0)
      + (if (x a : ℝ) < x b ∧ (x c : ℝ) < x b then (1:ℝ) else 0)
      + (if (x a : ℝ) < x c ∧ (x b : ℝ) < x c then (1:ℝ) else 0)) = 1 := by
    rw [MeasureTheory.integral_congr_ae (g := fun _ => (1:ℝ))]
    · simp
    · filter_upwards [ae_injective_vals n] with x hx
      exact rmax _ _ _ (hne x hx a b hab) (hne x hx a c hac) (hne x hx b c hbc)
  have smin : ∫ x : Fin n → Icc (0 : ℝ) 1,
      ((if (x a : ℝ) < x b ∧ (x a : ℝ) < x c then (1:ℝ) else 0)
      + (if (x b : ℝ) < x a ∧ (x b : ℝ) < x c then (1:ℝ) else 0)
      + (if (x c : ℝ) < x a ∧ (x c : ℝ) < x b then (1:ℝ) else 0)) = 1 := by
    rw [MeasureTheory.integral_congr_ae (g := fun _ => (1:ℝ))]
    · simp
    · filter_upwards [ae_injective_vals n] with x hx
      exact rmin _ _ _ (hne x hx a b hab) (hne x hx a c hac) (hne x hx b c hbc)
  have hsplit3 : ∀ f g h : (Fin n → Icc (0 : ℝ) 1) → ℝ,
      MeasureTheory.Integrable f → MeasureTheory.Integrable g → MeasureTheory.Integrable h →
      ∫ x, (f x + g x + h x) = (∫ x, f x) + (∫ x, g x) + ∫ x, h x := by
    intro f g h hf hg hh
    have hfg : MeasureTheory.Integrable (fun x => f x + g x) := hf.add hg
    rw [MeasureTheory.integral_add hfg hh, MeasureTheory.integral_add hf hg]
  replace smax := (hsplit3 _ _ _ (hG a b c) (hG b a c) (hG c a b)).symm.trans smax
  replace smin := (hsplit3 _ _ _ (hH a b c) (hH b a c) (hH c a b)).symm.trans smin
  rw [MeasureTheory.integral_congr_ae (g := fun x : Fin n → Icc (0 : ℝ) 1 =>
      (if (x a : ℝ) < x b ∧ (x c : ℝ) < x b then (1:ℝ) else 0)
      + (if (x b : ℝ) < x a ∧ (x b : ℝ) < x c then (1:ℝ) else 0))]
  · rw [MeasureTheory.integral_add (hG b a c) (hH b a c)]
    linarith
  · filter_upwards [ae_injective_vals n] with x hx
    exact rturn _ _ _ (hne x hx a b hab) (hne x hx a c hac) (hne x hx b c hbc)
lemma integral_turnCount (n : ℕ) (hn : 2 ≤ n) :
    ∫ x : Fin n → Icc (0 : ℝ) 1, (2 + turnCount n (fun i => (x i : ℝ)))
      = (2 * (n : ℝ) + 2) / 3 := by
  have h1 : MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure (Icc (0:ℝ) 1)) :=
    ⟨by rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]; simp⟩
  have hz : ∀ j : ℕ, Measurable (fun x : Fin n → Icc (0 : ℝ) 1 => zext (fun i => (x i : ℝ)) j) := by
    intro j
    unfold zext
    by_cases h : j < n
    · simp only [dif_pos h]
      exact measurable_subtype_coe.comp (measurable_pi_apply _)
    · simp only [dif_neg h]
      exact measurable_const
  have hint : ∀ j : ℕ, MeasureTheory.Integrable (fun x : Fin n → Icc (0 : ℝ) 1 =>
      if (zext (fun i => (x i : ℝ)) (j - 1) < zext (fun i => (x i : ℝ)) j ↔
            zext (fun i => (x i : ℝ)) (j + 1) < zext (fun i => (x i : ℝ)) j)
        then (1 : ℝ) else 0) := by
    intro j
    apply MeasureTheory.Integrable.of_bound (C := 1)
    · apply Measurable.aestronglyMeasurable
      refine Measurable.ite ?_ measurable_const measurable_const
      have A := measurableSet_lt (hz (j-1)) (hz j)
      have B := measurableSet_lt (hz (j+1)) (hz j)
      have : {x : Fin n → Icc (0 : ℝ) 1 | (zext (fun i => (x i : ℝ)) (j - 1) < zext (fun i => (x i : ℝ)) j ↔
            zext (fun i => (x i : ℝ)) (j + 1) < zext (fun i => (x i : ℝ)) j)} = ({x | zext (fun i => (x i : ℝ)) (j - 1) < zext (fun i => (x i : ℝ)) j} ∩ {x | zext (fun i => (x i : ℝ)) (j + 1) < zext (fun i => (x i : ℝ)) j}) ∪ ({x | zext (fun i => (x i : ℝ)) (j - 1) < zext (fun i => (x i : ℝ)) j}ᶜ ∩ {x | zext (fun i => (x i : ℝ)) (j + 1) < zext (fun i => (x i : ℝ)) j}ᶜ) := by
        ext x
        simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff]
        tauto
      rw [this]
      exact (A.inter B).union (A.compl.inter B.compl)
    · filter_upwards with x
      split_ifs <;> simp
  have hsum : ∀ s : Finset ℕ, MeasureTheory.Integrable (fun x : Fin n → Icc (0 : ℝ) 1 =>
      ∑ j ∈ s, if (zext (fun i => (x i : ℝ)) (j - 1) < zext (fun i => (x i : ℝ)) j ↔
            zext (fun i => (x i : ℝ)) (j + 1) < zext (fun i => (x i : ℝ)) j)
        then (1 : ℝ) else 0) ∧
      ∫ x : Fin n → Icc (0 : ℝ) 1, (∑ j ∈ s, if (zext (fun i => (x i : ℝ)) (j - 1) < zext (fun i => (x i : ℝ)) j ↔
            zext (fun i => (x i : ℝ)) (j + 1) < zext (fun i => (x i : ℝ)) j)
        then (1 : ℝ) else 0) = ∑ j ∈ s, ∫ x : Fin n → Icc (0 : ℝ) 1, (if (zext (fun i => (x i : ℝ)) (j - 1) < zext (fun i => (x i : ℝ)) j ↔
            zext (fun i => (x i : ℝ)) (j + 1) < zext (fun i => (x i : ℝ)) j)
        then (1 : ℝ) else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨(hint a).add ih.1, by rw [MeasureTheory.integral_add (hint a) ih.1, ih.2]⟩
  have hval : ∀ j ∈ Finset.Ioo 0 (n - 1), ∫ x : Fin n → Icc (0 : ℝ) 1,
      (if (zext (fun i => (x i : ℝ)) (j - 1) < zext (fun i => (x i : ℝ)) j ↔
            zext (fun i => (x i : ℝ)) (j + 1) < zext (fun i => (x i : ℝ)) j)
        then (1 : ℝ) else 0) = 2 / 3 := fun j hj =>
    integral_turn_indicator n j (Finset.mem_Ioo.1 hj).1 (by have := (Finset.mem_Ioo.1 hj).2; omega)
  have hcard : (Finset.Ioo 0 (n - 1)).card = n - 2 := by
    rw [Nat.card_Ioo]; omega
  unfold turnCount
  rw [MeasureTheory.integral_add (MeasureTheory.integrable_const _) (hsum _).1, (hsum _).2,
    Finset.sum_congr rfl hval, Finset.sum_const, hcard, nsmul_eq_mul, MeasureTheory.integral_const]
  simp only [MeasureTheory.probReal_univ, one_smul]
  rw [Nat.cast_sub hn]
  push_cast
  ring

theorem putnam_2023_b3
    (IsZigZag : {k : ℕ} → (Fin k → ℝ) → Prop)
    (IsZigZag_def : ∀ (k : ℕ) [NeZero k] (y : Fin k → ℝ),
      IsZigZag y ↔ k = 1 ∨ ((∀ i : Fin k, i + 1 < k → y (i + 1) ≠ y i)) ∧
        (∀ i : Fin k, i + 2 < k → (y (i + 2) < y (i + 1) ↔ y i < y (i + 1))))
    (n : ℕ)
    (hn : 2 ≤ n)
    (a : (Fin n → Icc (0 : ℝ) 1) → ℕ)
    (ha : ∀ x, IsGreatest {k | ∃ i : Fin k ↪o Fin n, IsZigZag ((↑) ∘ x ∘ i)} (a x)) :
    𝔼[(↑) ∘ a] = putnam_2023_b3_solution n := by
  have hae : ((↑) ∘ a : (Fin n → Icc (0 : ℝ) 1) → ℝ) =ᵐ[MeasureTheory.volume]
      (fun x => 2 + turnCount n (fun i => (x i : ℝ))) := by
    filter_upwards [ae_injective_vals n] with x hx
    show ((a x : ℕ) : ℝ) = _
    exact zigzag_max IsZigZag IsZigZag_def n hn x hx (a x) (ha x)
  have h1 : ∫ x, ((↑) ∘ a : (Fin n → Icc (0 : ℝ) 1) → ℝ) x
      = ∫ x : Fin n → Icc (0 : ℝ) 1, (2 + turnCount n (fun i => (x i : ℝ))) :=
    MeasureTheory.integral_congr_ae hae
  exact h1.trans (integral_turnCount n hn)

#print axioms putnam_2023_b3
