import Mathlib

open ProbabilityTheory Set

-- The answer below is PutnamBench's reference answer, given to the prover.
noncomputable abbrev putnam_2023_b3_solution : â„• â†’ â„ := (fun n : â„• â†¦ (2 * (n : â„) + 2) / 3)
/--
A sequence $y_1, y_2, \ldots, y_k$ of real numbers is called zigzag if $k = 1$, or if $y_2 - y_1, y_3 - y_2, \ldots, y_k - y_{k-1}$ are nonzero and alternate in sign. Let $X_1, X_2,\ldots, X_n$ be chosen independently from the uniform distribution on $[0,1]$. Let $a(X_1, X_2, \ldots, X_n)$ be the largest value of $k$ for which there exists an increasing sequence of integers $i_1, i_2, \ldots, i_k$ such that $X_{i_1}, X_{i_2}, \ldots, X_{i_k}$ is zigzag. Find the expected value of $a(X_1, X_2, \ldots, X_n)$ for $n \ge 2$.
-/
lemma ae_injective_vals (n : â„•) :
    âˆ€áµ x : Fin n â†’ Icc (0 : â„) 1, Function.Injective x := by
  have hatom : âˆ€ a : Icc (0:â„) 1, MeasureTheory.volume ({a} : Set (Icc (0:â„) 1)) = 0 := by
    intro a
    rw [volume_set_coe_def, comap_subtype_coe_apply measurableSet_Icc, image_singleton,
      Real.volume_singleton]
  have hprob : MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (Icc (0:â„) 1)) := âŸ¨by
    rw [volume_set_coe_def, comap_subtype_coe_apply measurableSet_Icc, image_univ,
      Subtype.range_coe, Real.volume_Icc]
    norm_numâŸ©
  have hms : MeasurableSet {p : Icc (0:â„) 1 Ã— Icc (0:â„) 1 | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hd : ((MeasureTheory.volume : MeasureTheory.Measure (Icc (0:â„) 1)).prod
      (MeasureTheory.volume : MeasureTheory.Measure (Icc (0:â„) 1)))
      {p : Icc (0:â„) 1 Ã— Icc (0:â„) 1 | p.1 = p.2} = 0 := by
    rw [MeasureTheory.Measure.prod_apply hms]
    have : âˆ€ a : Icc (0:â„) 1,
        Prod.mk a â»Â¹' {p : Icc (0:â„) 1 Ã— Icc (0:â„) 1 | p.1 = p.2} = {a} := by
      intro a
      ext b
      simp [eq_comm]
    simp [this, hatom]
  have key : âˆ€áµ x : Fin n â†’ Icc (0 : â„) 1, âˆ€ i j, i â‰  j â†’ x i â‰  x j := by
    rw [MeasureTheory.ae_all_iff]
    intro i
    rw [MeasureTheory.ae_all_iff]
    intro j
    by_cases hij : i = j
    Â· exact Filter.Eventually.of_forall (fun x h => absurd hij h)
    Â· have hI : IndepFun (fun x : Fin n â†’ Icc (0:â„) 1 => x i) (fun x => x j)
          (MeasureTheory.Measure.pi fun _ => MeasureTheory.volume) :=
        (iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)).indepFun hij
      have hm := (indepFun_iff_map_prod_eq_prod_map_map
        (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).1 hI
      rw [(MeasureTheory.measurePreserving_eval _ i).map_eq,
        (MeasureTheory.measurePreserving_eval _ j).map_eq] at hm
      rw [MeasureTheory.volume_pi, MeasureTheory.ae_iff]
      have hset : {x : Fin n â†’ Icc (0:â„) 1 | Â¬ (i â‰  j â†’ x i â‰  x j)}
          = (fun x : Fin n â†’ Icc (0:â„) 1 => (x i, x j)) â»Â¹'
            {p : Icc (0:â„) 1 Ã— Icc (0:â„) 1 | p.1 = p.2} := by
        ext x
        simp [hij]
      rw [hset, â† MeasureTheory.Measure.map_apply (by fun_prop) hms, hm, hd]
  filter_upwards [key] with x hx i j h
  by_contra hne
  exact hx i j hne h
noncomputable def zext {n : â„•} (y : Fin n â†’ â„) (j : â„•) : â„ :=
  if h : j < n then y âŸ¨j, hâŸ© else 0

-- Number of interior indices `j âˆˆ (0, n-1)` at which `y` has a strict local extremum.
noncomputable def turnCount (n : â„•) (y : Fin n â†’ â„) : â„ :=
  âˆ‘ j âˆˆ Finset.Ioo 0 (n - 1),
    if (zext y (j - 1) < zext y j â†” zext y (j + 1) < zext y j) then (1 : â„) else 0

-- Combinatorial core: for distinct values, the max zigzag length is 2 + number of turns.
lemma zext_lt {n : â„•} (y : Fin n â†’ â„) {j : â„•} (h : j < n) : zext y j = y âŸ¨j, hâŸ© := by
  simp [zext, h]

lemma run_lemma (n : â„•) (z : â„• â†’ â„) (hz : âˆ€ u v, u < n â†’ v < n â†’ z u = z v â†’ u = v)
    (a b : â„•) (hab : a < b) (hb : b < n)
    (hno : âˆ€ j, a < j â†’ j < b â†’ Â¬ (z (j-1) < z j â†” z (j+1) < z j)) :
    (z a < z b â†” z a < z (a+1)) âˆ§ (z a < z b â†” z (b-1) < z b) := by
  have hne : âˆ€ j, j + 1 < n â†’ z j â‰  z (j+1) := by
    intro j hj h
    have := hz j (j+1) (by omega) hj h
    omega
  have h : âˆ€ j, a â‰¤ j â†’ j < b â†’ (z j < z (j+1) â†” z a < z (a+1)) := by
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
      Â· have h4 : Â¬ z (j+1+1) < z (j+1) := not_lt.mpr h3.le
        have h5 : z j < z (j+1) := by
          by_contra hc
          exact h1 (iff_of_false hc h4)
        exact iff_of_true h3 h5
      Â· have h4 : Â¬ z (j+1) < z (j+1+1) := not_lt.mpr h3.le
        have h5 : Â¬ z j < z (j+1) := fun hc => h1 (iff_of_true hc h3)
        exact iff_of_false h4 h5
  have key : z a < z b â†” z a < z (a+1) := by
    by_cases hP : z a < z (a+1)
    Â· have : âˆ€ j, a + 1 â‰¤ j â†’ j â‰¤ b â†’ z a < z j := by
        intro j haj
        induction j, haj using Nat.le_induction with
        | base => intro _; exact hP
        | succ j haj ih =>
          intro hjb
          exact (ih (by omega)).trans ((h j (by omega) (by omega)).mpr hP)
      exact iff_of_true (this b (by omega) le_rfl) hP
    Â· have : âˆ€ j, a + 1 â‰¤ j â†’ j â‰¤ b â†’ z j < z a := by
        intro j haj
        induction j, haj using Nat.le_induction with
        | base => intro _; exact lt_of_le_of_ne (not_lt.mp hP) (hne a (by omega)).symm
        | succ j haj ih =>
          intro hjb
          have h1 : Â¬ z j < z (j+1) := fun c => hP ((h j (by omega) (by omega)).mp c)
          have h2 := lt_of_le_of_ne (not_lt.mp h1) (hne j (by omega)).symm
          exact h2.trans (ih (by omega))
      exact iff_of_false (not_lt.mpr (this b (by omega) le_rfl).le) hP
  refine âŸ¨key, ?_âŸ©
  have := h (b-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 â‰¤ b)] at this
  exact key.trans this.symm

lemma zz_iff (IsZigZag : {k : â„•} â†’ (Fin k â†’ â„) â†’ Prop)
    (IsZigZag_def : âˆ€ (k : â„•) [NeZero k] (y : Fin k â†’ â„),
      IsZigZag y â†” k = 1 âˆ¨ ((âˆ€ i : Fin k, i + 1 < k â†’ y (i + 1) â‰  y i)) âˆ§
        (âˆ€ i : Fin k, i + 2 < k â†’ (y (i + 2) < y (i + 1) â†” y i < y (i + 1))))
    (k : â„•) (hk : 2 â‰¤ k) (y : Fin k â†’ â„) (w : â„• â†’ â„)
    (hw : âˆ€ t (h : t < k), y âŸ¨t, hâŸ© = w t) :
    IsZigZag y â†” (âˆ€ t, t+1<k â†’ w (t+1) â‰  w t) âˆ§
      (âˆ€ t, t+2<k â†’ (w (t+2) < w (t+1) â†” w t < w (t+1))) := by
  haveI : NeZero k := âŸ¨by omegaâŸ©
  have hadd1 : âˆ€ (i : Fin k) (h : i.val + 1 < k), i + 1 = âŸ¨i.val+1, hâŸ© := by
    intro i h
    apply Fin.ext
    first
      | (rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]; exact Nat.mod_eq_of_lt h)
      | simp [Fin.val_add, Nat.mod_eq_of_lt h]
  have h2eq : (2 : Fin k) = 1 + 1 := by
    first
      | exact Fin.ext (Nat.add_mod 1 1 k)
      | exact one_add_one_eq_two.symm
  have hadd2 : âˆ€ (i : Fin k) (h : i.val + 2 < k), i + 2 = âŸ¨i.val+2, hâŸ© := by
    intro i h
    rw [h2eq, â† add_assoc, hadd1 i (by omega), hadd1 âŸ¨i.val+1, by omegaâŸ© h]
  have e : âˆ€ j : Fin k, y j = w j.val := fun j => hw _ j.isLt
  rw [IsZigZag_def k y]
  constructor
  Â· rintro (h | âŸ¨h1, h2âŸ©)
    Â· omega
    Â· refine âŸ¨fun t ht => ?_, fun t ht => ?_âŸ©
      Â· have := h1 âŸ¨t, by omegaâŸ© ht
        rw [hadd1 âŸ¨t, by omegaâŸ© ht, e, e] at this
        exact this
      Â· have := h2 âŸ¨t, by omegaâŸ© ht
        rw [hadd1 âŸ¨t, by omegaâŸ© (show t + 1 < k by omega), hadd2 âŸ¨t, by omegaâŸ© ht,
          e, e, e] at this
        exact this
  Â· rintro âŸ¨h1, h2âŸ©
    right
    refine âŸ¨fun i hi => ?_, fun i hi => ?_âŸ©
    Â· rw [hadd1 i hi, e, e]
      exact h1 _ hi
    Â· rw [hadd1 i (by omega), hadd2 i hi, e, e, e]
      exact h2 _ hi

lemma zigzag_max
    (IsZigZag : {k : â„•} â†’ (Fin k â†’ â„) â†’ Prop)
    (IsZigZag_def : âˆ€ (k : â„•) [NeZero k] (y : Fin k â†’ â„),
      IsZigZag y â†” k = 1 âˆ¨ ((âˆ€ i : Fin k, i + 1 < k â†’ y (i + 1) â‰  y i)) âˆ§
        (âˆ€ i : Fin k, i + 2 < k â†’ (y (i + 2) < y (i + 1) â†” y i < y (i + 1))))
    (n : â„•) (hn : 2 â‰¤ n) (x : Fin n â†’ Icc (0 : â„) 1) (hx : Function.Injective x)
    (m : â„•) (hm : IsGreatest {k | âˆƒ i : Fin k â†ªo Fin n, IsZigZag ((â†‘) âˆ˜ x âˆ˜ i)} m) :
    (m : â„) = 2 + turnCount n (fun i => (x i : â„)) := by
  classical
  have hzv : âˆ€ u (h : u < n), zext (fun i => (x i : â„)) u = (x âŸ¨u, hâŸ© : â„) :=
    fun u h => zext_lt _ h
  have hz : âˆ€ u v, u < n â†’ v < n â†’
      zext (fun i => (x i : â„)) u = zext (fun i => (x i : â„)) v â†’ u = v := by
    intro u v hu hv h
    rw [hzv u hu, hzv v hv] at h
    have := hx (Subtype.ext h)
    exact congrArg Fin.val this
  unfold turnCount
  generalize zext (fun i => (x i : â„)) = z at hzv hz âŠ¢
  obtain âŸ¨U, hUâŸ© : âˆƒ U : Finset â„•, âˆ€ j, j âˆˆ U â†”
      (0 < j âˆ§ j < n-1) âˆ§ (z (j - 1) < z j â†” z (j + 1) < z j) :=
    âŸ¨(Finset.Ioo 0 (n-1)).filter (fun j => (z (j - 1) < z j â†” z (j + 1) < z j)),
      fun j => by rw [Finset.mem_filter, Finset.mem_Ioo]âŸ©
  have hsum : (âˆ‘ j âˆˆ Finset.Ioo 0 (n - 1),
      if (z (j - 1) < z j â†” z (j + 1) < z j) then (1 : â„) else 0) = U.card := by
    rw [Finset.sum_boole]
    congr 2
    ext j
    rw [Finset.mem_filter, Finset.mem_Ioo, hU]
  rw [hsum]
  have core : âˆ€ a b c : â„•, a < b â†’ b < c â†’ c < n â†’ z b â‰  z a â†’ z c â‰  z b â†’
      (z c < z b â†” z a < z b) â†’
      âˆƒ j, a < j âˆ§ j < c âˆ§ j âˆˆ U âˆ§ (z (j-1) < z j â†” z a < z b) := by
    intro a b c hab hbc hc h1 h2 h3
    have hne : âˆ€ u v, u < n â†’ v < n â†’ u â‰  v â†’ z u â‰  z v :=
      fun u v hu hv h e => h (hz u v hu hv e)
    by_cases hd : z a < z b
    Â· have hcb := h3.mpr hd
      obtain âŸ¨j, hj, hmaxâŸ© := Finset.exists_max_image (Finset.Icc a c) z
        âŸ¨b, Finset.mem_Icc.mpr âŸ¨by omega, by omegaâŸ©âŸ©
      rw [Finset.mem_Icc] at hj
      have hb := hmax b (Finset.mem_Icc.mpr âŸ¨by omega, by omegaâŸ©)
      have ja : j â‰  a := by
        intro e; rw [e] at hb; linarith
      have jc : j â‰  c := by
        intro e; rw [e] at hb; linarith
      have l1 : z (j-1) < z j := lt_of_le_of_ne
        (hmax _ (Finset.mem_Icc.mpr âŸ¨by omega, by omegaâŸ©))
        (hne _ _ (by omega) (by omega) (by omega))
      have l2 : z (j+1) < z j := lt_of_le_of_ne
        (hmax _ (Finset.mem_Icc.mpr âŸ¨by omega, by omegaâŸ©))
        (hne _ _ (by omega) (by omega) (by omega))
      exact âŸ¨j, by omega, by omega, (hU j).mpr âŸ¨âŸ¨by omega, by omegaâŸ©, iff_of_true l1 l2âŸ©,
        iff_of_true l1 hdâŸ©
    Â· have hba : z b < z a := lt_of_le_of_ne (not_lt.mp hd) h1
      have hbc' : z b < z c := lt_of_le_of_ne (not_lt.mp (fun h => hd (h3.mp h))) h2.symm
      obtain âŸ¨j, hj, hminâŸ© := Finset.exists_min_image (Finset.Icc a c) z
        âŸ¨b, Finset.mem_Icc.mpr âŸ¨by omega, by omegaâŸ©âŸ©
      rw [Finset.mem_Icc] at hj
      have hb := hmin b (Finset.mem_Icc.mpr âŸ¨by omega, by omegaâŸ©)
      have ja : j â‰  a := by
        intro e; rw [e] at hb; linarith
      have jc : j â‰  c := by
        intro e; rw [e] at hb; linarith
      have l1 : z j < z (j-1) := lt_of_le_of_ne
        (hmin _ (Finset.mem_Icc.mpr âŸ¨by omega, by omegaâŸ©))
        (hne _ _ (by omega) (by omega) (by omega))
      have l2 : z j < z (j+1) := lt_of_le_of_ne
        (hmin _ (Finset.mem_Icc.mpr âŸ¨by omega, by omegaâŸ©))
        (hne _ _ (by omega) (by omega) (by omega))
      exact âŸ¨j, by omega, by omega, (hU j).mpr âŸ¨âŸ¨by omega, by omegaâŸ©,
        iff_of_false (not_lt.mpr l1.le) (not_lt.mpr l2.le)âŸ©,
        iff_of_false (not_lt.mpr l1.le) hdâŸ©
  have upper : âˆ€ k, k âˆˆ {k | âˆƒ i : Fin k â†ªo Fin n, IsZigZag ((â†‘) âˆ˜ x âˆ˜ i)} â†’
      k â‰¤ 2 + U.card := by
    rintro k âŸ¨i, hiâŸ©
    by_cases hk : k â‰¤ 2
    Â· omega
    obtain âŸ¨p, hpâŸ© : âˆƒ p : â„• â†’ â„•, âˆ€ t (h : t < k), p t = (i âŸ¨t, hâŸ©).val :=
      âŸ¨fun t => if h : t < k then (i âŸ¨t,hâŸ©).val else 0, fun t h => dif_pos hâŸ©
    have hpn : âˆ€ t, t < k â†’ p t < n := fun t h => by
      rw [hp t h]; exact (i âŸ¨t,hâŸ©).isLt
    have hpm : âˆ€ s t, s < t â†’ t < k â†’ p s < p t := by
      intro s t hst ht
      rw [hp s (by omega), hp t ht]
      exact i.strictMono (show (âŸ¨s, by omegaâŸ© : Fin k) < âŸ¨t, htâŸ© from hst)
    have hi' : (âˆ€ t, t+1<k â†’ z (p (t+1)) â‰  z (p t)) âˆ§ (âˆ€ t, t+2<k â†’
        (z (p (t+2)) < z (p (t+1)) â†” z (p t) < z (p (t+1)))) :=
      (zz_iff IsZigZag IsZigZag_def k (by omega) _ (fun t => z (p t))
        (by
          intro t h
          show (x (i âŸ¨t, hâŸ©) : â„) = z (p t)
          rw [hp t h]
          exact (hzv _ (i âŸ¨t,hâŸ©).isLt).symm)).mp hi
    obtain âŸ¨hne, haltâŸ© := hi'
    have ex : âˆ€ t, âˆƒ j, t + 2 < k â†’ p t < j âˆ§ j < p (t+2) âˆ§ j âˆˆ U âˆ§
        (z (j-1) < z j â†” z (p t) < z (p (t+1))) := by
      intro t
      by_cases ht : t + 2 < k
      Â· obtain âŸ¨j, hjâŸ© := core _ _ _ (hpm t (t+1) (by omega) (by omega))
          (hpm (t+1) (t+2) (by omega) ht) (hpn (t+2) ht) (hne t (by omega))
          (hne (t+1) ht) (halt t ht)
        exact âŸ¨j, fun _ => hjâŸ©
      Â· exact âŸ¨0, fun h => absurd h htâŸ©
    choose f hf using ex
    have aux : âˆ€ s s', s < s' â†’ s' < k - 2 â†’ f s â‰  f s' := by
      intro s s' hss hs' e
      obtain âŸ¨a1, a2, a3, a4âŸ© := hf s (by omega)
      obtain âŸ¨b1, b2, b3, b4âŸ© := hf s' (by omega)
      by_cases hc : s' = s + 1
      Â· subst hc
        rw [e] at a4
        have hh : z (p s) < z (p (s+1)) â†” z (p (s+1)) < z (p (s+1+1)) := a4.symm.trans b4
        have hal := halt s (by omega)
        have hn1 := hne (s+1) (by omega)
        rcases lt_or_gt_of_ne hn1 with hl | hl
        Â· have q1 := hh.mp (hal.mp hl)
          exact lt_asymm hl q1
        Â· have q1 := hal.mpr (hh.mpr hl)
          exact lt_asymm hl q1
      Â· have : p (s+2) â‰¤ p s' := by
          rcases Nat.lt_or_ge (s+2) s' with h | h
          Â· exact (hpm _ _ h (by omega)).le
          Â· have : s' = s+2 := by omega
            rw [this]
        omega
    have : (Finset.range (k-2)).card â‰¤ U.card := by
      apply Finset.card_le_card_of_injOn f
      Â· intro t ht
        have ht' : t < k - 2 := by simpa using ht
        exact (hf t (by omega)).2.2.1
      Â· intro t ht t' ht' e
        have h1 : t < k - 2 := by simpa using ht
        have h2 : t' < k - 2 := by simpa using ht'
        rcases lt_trichotomy t t' with h | h | h
        Â· exact absurd e (aux t t' h h2)
        Â· exact h
        Â· exact absurd e.symm (aux t' t h h1)
    rw [Finset.card_range] at this
    omega
  have lower : 2 + U.card âˆˆ {k | âˆƒ i : Fin k â†ªo Fin n, IsZigZag ((â†‘) âˆ˜ x âˆ˜ i)} := by
    obtain âŸ¨V, hVâŸ© : âˆƒ V : Finset â„•, V = insert 0 (insert (n-1) U) := âŸ¨_, rflâŸ©
    have hUn : âˆ€ j âˆˆ U, 0 < j âˆ§ j < n-1 := fun j hj => ((hU j).mp hj).1
    have hcard : V.card = 2 + U.card := by
      have h1 : n-1 âˆ‰ U := by
        intro h; have := hUn _ h; omega
      have h2 : 0 âˆ‰ insert (n-1) U := by
        rw [Finset.mem_insert]
        rintro (h | h)
        Â· omega
        Â· have := hUn _ h; omega
      rw [hV, Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1]
      omega
    have hVn : âˆ€ v âˆˆ V, v < n := by
      intro v hv
      rw [hV, Finset.mem_insert, Finset.mem_insert] at hv
      rcases hv with h | h | h
      Â· omega
      Â· omega
      Â· have := hUn _ h; omega
    obtain âŸ¨e, he1, he2âŸ© : âˆƒ e : Fin (2+U.card) â†ªo â„•, (âˆ€ t, e t âˆˆ V) âˆ§
        (âˆ€ v âˆˆ V, âˆƒ s, e s = v) :=
      âŸ¨V.orderEmbOfFin hcard, fun t => V.orderEmbOfFin_mem hcard t, fun v hv => by
        have : v âˆˆ Set.range (V.orderEmbOfFin hcard) := by
          rw [Finset.range_orderEmbOfFin]; exact hv
        exact thisâŸ©
    rw [Set.mem_setOf_eq]
    refine âŸ¨OrderEmbedding.ofStrictMono (fun t => (âŸ¨e t, hVn _ (he1 t)âŸ© : Fin n))
      (fun s t h => e.strictMono h), ?_âŸ©
    obtain âŸ¨p, hpâŸ© : âˆƒ p : â„• â†’ â„•, âˆ€ t (h : t < 2+U.card), p t = e âŸ¨t, hâŸ© :=
      âŸ¨fun t => if h : t < 2+U.card then e âŸ¨t,hâŸ© else 0, fun t h => dif_pos hâŸ©
    have hpV : âˆ€ t, t < 2+U.card â†’ p t âˆˆ V := fun t h => by
      rw [hp t h]; exact he1 _
    have hpn : âˆ€ t, t < 2+U.card â†’ p t < n := fun t h => hVn _ (hpV t h)
    have hpm : âˆ€ s t, s < t â†’ t < 2+U.card â†’ p s < p t := by
      intro s t hst ht
      rw [hp s (by omega), hp t ht]
      exact e.strictMono (show (âŸ¨s, by omegaâŸ© : Fin (2+U.card)) < âŸ¨t, htâŸ© from hst)
    have hsurj : âˆ€ v âˆˆ V, âˆƒ s, s < 2+U.card âˆ§ p s = v := by
      intro v hv
      obtain âŸ¨s, hsâŸ© := he2 v hv
      exact âŸ¨s.val, s.isLt, (hp _ s.isLt).trans hsâŸ©
    have hgap : âˆ€ t, t + 1 < 2+U.card â†’ âˆ€ j, p t < j â†’ j < p (t+1) â†’
        Â¬ (z (j-1) < z j â†” z (j+1) < z j) := by
      intro t ht j h1 h2 hT
      have := hpn (t+1) ht
      have hjU : j âˆˆ U := (hU j).mpr âŸ¨âŸ¨by omega, by omegaâŸ©, hTâŸ©
      have hjV : j âˆˆ V := by
        rw [hV]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hjU)
      obtain âŸ¨s, hs0, hs1âŸ© := hsurj j hjV
      rcases Nat.lt_or_ge t s with h | h
      Â· rcases Nat.lt_or_ge (t+1) s with h' | h'
        Â· have := hpm _ _ h' hs0; omega
        Â· have : s = t+1 := by omega
          subst this; omega
      Â· rcases Nat.lt_or_ge s t with h' | h'
        Â· have := hpm _ _ h' (by omega); omega
        Â· have : s = t := by omega
          subst this; omega
    refine (zz_iff IsZigZag IsZigZag_def _ (by omega) _ (fun t => z (p t))
      (by
        intro t h
        show (x âŸ¨e âŸ¨t, hâŸ©, hVn _ (he1 _)âŸ© : â„) = z (p t)
        rw [hp t h]
        exact (hzv _ (hVn _ (he1 _))).symm)).mpr âŸ¨?_, ?_âŸ©
    Â· intro t ht h
      have := hz _ _ (hpn _ ht) (hpn t (by omega)) h
      have := hpm t (t+1) (by omega) ht
      omega
    Â· intro t ht
      have hab := hpm t (t+1) (by omega) (by omega)
      have hbc := hpm (t+1) (t+2) (by omega) ht
      have hc := hpn (t+2) ht
      have hbU : p (t+1) âˆˆ U := by
        have := hpV (t+1) (by omega)
        rw [hV, Finset.mem_insert, Finset.mem_insert] at this
        rcases this with h | h | h
        Â· omega
        Â· omega
        Â· exact h
      have hT := ((hU _).mp hbU).2
      have r1 := run_lemma n z hz _ _ hab (by omega) (hgap t (by omega))
      have r2 := run_lemma n z hz _ _ hbc hc (hgap (t+1) ht)
      have n1 : z (p (t+2)) â‰  z (p (t+1)) := by
        intro h
        have := hz _ _ hc (by omega) h
        omega
      have e1 : z (p (t+2)) < z (p (t+1)) â†” Â¬ z (p (t+1)) < z (p (t+2)) :=
        âŸ¨fun h => lt_asymm h, fun h => lt_of_le_of_ne (not_lt.mp h) n1âŸ©
      have n2 : z (p (t+1) + 1) â‰  z (p (t+1)) := by
        intro h
        have := hz _ _ (by omega) (by omega) h
        omega
      have e2 : z (p (t+1)+1) < z (p (t+1)) â†” Â¬ z (p (t+1)) < z (p (t+1)+1) :=
        âŸ¨fun h => lt_asymm h, fun h => lt_of_le_of_ne (not_lt.mp h) n2âŸ©
      exact e1.trans ((not_congr r2.1).trans (e2.symm.trans (hT.symm.trans r1.2.symm)))
  have : m = 2 + U.card := le_antisymm (upper m hm.1) (hm.2 lower)
  simp [this]
lemma integral_turn_indicator (n j : â„•) (hj0 : 0 < j) (hjn : j + 1 < n) :
    âˆ« x : Fin n â†’ Icc (0 : â„) 1,
      (if (zext (fun i => (x i : â„)) (j - 1) < zext (fun i => (x i : â„)) j â†”
            zext (fun i => (x i : â„)) (j + 1) < zext (fun i => (x i : â„)) j)
        then (1 : â„) else 0) = 2 / 3 := by
  classical
  have hprob : MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (Icc (0:â„) 1)) :=
    âŸ¨by rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]; simpâŸ©
  obtain âŸ¨a, haâŸ© : âˆƒ a : Fin n, a = âŸ¨j - 1, by omegaâŸ© := âŸ¨_, rflâŸ©
  obtain âŸ¨b, hbâŸ© : âˆƒ b : Fin n, b = âŸ¨j, by omegaâŸ© := âŸ¨_, rflâŸ©
  obtain âŸ¨c, hcâŸ© : âˆƒ c : Fin n, c = âŸ¨j + 1, by omegaâŸ© := âŸ¨_, rflâŸ©
  have hab : a â‰  b := by
    rw [ha, hb]; intro h; have := Fin.mk.inj h; omega
  have hac : a â‰  c := by
    rw [ha, hc]; intro h; have := Fin.mk.inj h; omega
  have hbc : b â‰  c := by
    rw [hb, hc]; intro h; have := Fin.mk.inj h; omega
  have za : âˆ€ x : Fin n â†’ Icc (0 : â„) 1, zext (fun i => (x i : â„)) (j - 1) = (x a : â„) := by
    intro x; subst ha; unfold zext; rw [dif_pos (by omega)]
  have zb : âˆ€ x : Fin n â†’ Icc (0 : â„) 1, zext (fun i => (x i : â„)) j = (x b : â„) := by
    intro x; subst hb; unfold zext; rw [dif_pos (by omega)]
  have zc : âˆ€ x : Fin n â†’ Icc (0 : â„) 1, zext (fun i => (x i : â„)) (j + 1) = (x c : â„) := by
    intro x; subst hc; unfold zext; rw [dif_pos (by omega)]
  simp only [za, zb, zc]
  have hsym : âˆ€ (Ïƒ : Equiv.Perm (Fin n)) (F : (Fin n â†’ Icc (0 : â„) 1) â†’ â„),
      âˆ« x : Fin n â†’ Icc (0 : â„) 1, F (fun i => x (Ïƒ i))
        = âˆ« x : Fin n â†’ Icc (0 : â„) 1, F x := by
    intro Ïƒ F
    have mp := MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : Fin n => Icc (0:â„) 1) Ïƒ.symm
    have key : âˆ€ x : Fin n â†’ Icc (0 : â„) 1,
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Icc (0:â„) 1) Ïƒ.symm) x
          = fun i => x (Ïƒ i) := by
      intro x; funext i
      obtain âŸ¨k, rflâŸ© : âˆƒ k, Ïƒ.symm k = i := âŸ¨Ïƒ i, by simpâŸ©
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
      all_goals simp
    have h := mp.integral_comp' F
    simp only [key] at h
    exact h
  have hm : âˆ€ i : Fin n, Measurable (fun x : Fin n â†’ Icc (0 : â„) 1 => (x i : â„)) :=
    fun i => measurable_subtype_coe.comp (measurable_pi_apply i)
  have hint : âˆ€ (P : (Fin n â†’ Icc (0 : â„) 1) â†’ Prop) [DecidablePred P], MeasurableSet {x | P x} â†’
      MeasureTheory.Integrable (fun x => if P x then (1:â„) else 0) := by
    intro P _ hP
    exact MeasureTheory.Integrable.of_bound
      (Measurable.ite hP measurable_const measurable_const).aestronglyMeasurable 1
      (MeasureTheory.ae_of_all _ fun x => by split_ifs <;> simp)
  have hG : âˆ€ p q r : Fin n, MeasureTheory.Integrable (fun x : Fin n â†’ Icc (0 : â„) 1 =>
      if (x q : â„) < x p âˆ§ (x r : â„) < x p then (1:â„) else 0) := fun p q r =>
    hint _ ((measurableSet_lt (hm q) (hm p)).inter (measurableSet_lt (hm r) (hm p)))
  have hH : âˆ€ p q r : Fin n, MeasureTheory.Integrable (fun x : Fin n â†’ Icc (0 : â„) 1 =>
      if (x p : â„) < x q âˆ§ (x p : â„) < x r then (1:â„) else 0) := fun p q r =>
    hint _ ((measurableSet_lt (hm p) (hm q)).inter (measurableSet_lt (hm p) (hm r)))
  have rmax : âˆ€ p q r : â„, p â‰  q â†’ p â‰  r â†’ q â‰  r â†’
      (if q < p âˆ§ r < p then (1:â„) else 0) + (if p < q âˆ§ r < q then 1 else 0)
        + (if p < r âˆ§ q < r then 1 else 0) = 1 := by
    intro p q r h1 h2 h3
    rcases lt_or_gt_of_ne h1 with h1|h1 <;> rcases lt_or_gt_of_ne h2 with h2|h2 <;>
      rcases lt_or_gt_of_ne h3 with h3|h3 <;>
      first
        | (exfalso; linarith)
        | simp [h1, h2, h3, h1.not_gt, h2.not_gt, h3.not_gt]
  have rmin : âˆ€ p q r : â„, p â‰  q â†’ p â‰  r â†’ q â‰  r â†’
      (if p < q âˆ§ p < r then (1:â„) else 0) + (if q < p âˆ§ q < r then 1 else 0)
        + (if r < p âˆ§ r < q then 1 else 0) = 1 := by
    intro p q r h1 h2 h3
    rcases lt_or_gt_of_ne h1 with h1|h1 <;> rcases lt_or_gt_of_ne h2 with h2|h2 <;>
      rcases lt_or_gt_of_ne h3 with h3|h3 <;>
      first
        | (exfalso; linarith)
        | simp [h1, h2, h3, h1.not_gt, h2.not_gt, h3.not_gt]
  have rturn : âˆ€ p q r : â„, p â‰  q â†’ p â‰  r â†’ q â‰  r â†’
      (if (p < q â†” r < q) then (1:â„) else 0) =
        (if p < q âˆ§ r < q then (1:â„) else 0) + (if q < p âˆ§ q < r then 1 else 0) := by
    intro p q r h1 h2 h3
    rcases lt_or_gt_of_ne h1 with h1|h1 <;> rcases lt_or_gt_of_ne h3 with h3|h3 <;>
      simp [h1, h3, h1.not_gt, h3.not_gt]
  have hne : âˆ€ x : Fin n â†’ Icc (0 : â„) 1, Function.Injective x â†’ âˆ€ p q : Fin n, p â‰  q â†’
      (x p : â„) â‰  (x q : â„) := fun x hx p q h e => h (hx (Subtype.ext e))
  have e1 := hsym (Equiv.swap a b)
    (fun x => if (x a : â„) < x b âˆ§ (x c : â„) < x b then (1:â„) else 0)
  have e2 := hsym (Equiv.swap b c)
    (fun x => if (x a : â„) < x b âˆ§ (x c : â„) < x b then (1:â„) else 0)
  have e3 := hsym (Equiv.swap a b)
    (fun x => if (x b : â„) < x a âˆ§ (x b : â„) < x c then (1:â„) else 0)
  have e4 := hsym (Equiv.swap b c)
    (fun x => if (x b : â„) < x a âˆ§ (x b : â„) < x c then (1:â„) else 0)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm] at e1 e3
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hab hac] at e2 e4
  have smax : âˆ« x : Fin n â†’ Icc (0 : â„) 1,
      ((if (x b : â„) < x a âˆ§ (x c : â„) < x a then (1:â„) else 0)
      + (if (x a : â„) < x b âˆ§ (x c : â„) < x b then (1:â„) else 0)
      + (if (x a : â„) < x c âˆ§ (x b : â„) < x c then (1:â„) else 0)) = 1 := by
    rw [MeasureTheory.integral_congr_ae (g := fun _ => (1:â„))]
    Â· simp
    Â· filter_upwards [ae_injective_vals n] with x hx
      exact rmax _ _ _ (hne x hx a b hab) (hne x hx a c hac) (hne x hx b c hbc)
  have smin : âˆ« x : Fin n â†’ Icc (0 : â„) 1,
      ((if (x a : â„) < x b âˆ§ (x a : â„) < x c then (1:â„) else 0)
      + (if (x b : â„) < x a âˆ§ (x b : â„) < x c then (1:â„) else 0)
      + (if (x c : â„) < x a âˆ§ (x c : â„) < x b then (1:â„) else 0)) = 1 := by
    rw [MeasureTheory.integral_congr_ae (g := fun _ => (1:â„))]
    Â· simp
    Â· filter_upwards [ae_injective_vals n] with x hx
      exact rmin _ _ _ (hne x hx a b hab) (hne x hx a c hac) (hne x hx b c hbc)
  have hsplit3 : âˆ€ f g h : (Fin n â†’ Icc (0 : â„) 1) â†’ â„,
      MeasureTheory.Integrable f â†’ MeasureTheory.Integrable g â†’ MeasureTheory.Integrable h â†’
      âˆ« x, (f x + g x + h x) = (âˆ« x, f x) + (âˆ« x, g x) + âˆ« x, h x := by
    intro f g h hf hg hh
    have hfg : MeasureTheory.Integrable (fun x => f x + g x) := hf.add hg
    rw [MeasureTheory.integral_add hfg hh, MeasureTheory.integral_add hf hg]
  replace smax := (hsplit3 _ _ _ (hG a b c) (hG b a c) (hG c a b)).symm.trans smax
  replace smin := (hsplit3 _ _ _ (hH a b c) (hH b a c) (hH c a b)).symm.trans smin
  rw [MeasureTheory.integral_congr_ae (g := fun x : Fin n â†’ Icc (0 : â„) 1 =>
      (if (x a : â„) < x b âˆ§ (x c : â„) < x b then (1:â„) else 0)
      + (if (x b : â„) < x a âˆ§ (x b : â„) < x c then (1:â„) else 0))]
  Â· rw [MeasureTheory.integral_add (hG b a c) (hH b a c)]
    linarith
  Â· filter_upwards [ae_injective_vals n] with x hx
    exact rturn _ _ _ (hne x hx a b hab) (hne x hx a c hac) (hne x hx b c hbc)
lemma integral_turnCount (n : â„•) (hn : 2 â‰¤ n) :
    âˆ« x : Fin n â†’ Icc (0 : â„) 1, (2 + turnCount n (fun i => (x i : â„)))
      = (2 * (n : â„) + 2) / 3 := by
  have h1 : MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure (Icc (0:â„) 1)) :=
    âŸ¨by rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]; simpâŸ©
  have hz : âˆ€ j : â„•, Measurable (fun x : Fin n â†’ Icc (0 : â„) 1 => zext (fun i => (x i : â„)) j) := by
    intro j
    unfold zext
    by_cases h : j < n
    Â· simp only [dif_pos h]
      exact measurable_subtype_coe.comp (measurable_pi_apply _)
    Â· simp only [dif_neg h]
      exact measurable_const
  have hint : âˆ€ j : â„•, MeasureTheory.Integrable (fun x : Fin n â†’ Icc (0 : â„) 1 =>
      if (zext (fun i => (x i : â„)) (j - 1) < zext (fun i => (x i : â„)) j â†”
            zext (fun i => (x i : â„)) (j + 1) < zext (fun i => (x i : â„)) j)
        then (1 : â„) else 0) := by
    intro j
    apply MeasureTheory.Integrable.of_bound (C := 1)
    Â· apply Measurable.aestronglyMeasurable
      refine Measurable.ite ?_ measurable_const measurable_const
      have A := measurableSet_lt (hz (j-1)) (hz j)
      have B := measurableSet_lt (hz (j+1)) (hz j)
      have : {x : Fin n â†’ Icc (0 : â„) 1 | (zext (fun i => (x i : â„)) (j - 1) < zext (fun i => (x i : â„)) j â†”
            zext (fun i => (x i : â„)) (j + 1) < zext (fun i => (x i : â„)) j)} = ({x | zext (fun i => (x i : â„)) (j - 1) < zext (fun i => (x i : â„)) j} âˆ© {x | zext (fun i => (x i : â„)) (j + 1) < zext (fun i => (x i : â„)) j}) âˆª ({x | zext (fun i => (x i : â„)) (j - 1) < zext (fun i => (x i : â„)) j}á¶œ âˆ© {x | zext (fun i => (x i : â„)) (j + 1) < zext (fun i => (x i : â„)) j}á¶œ) := by
        ext x
        simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff]
        tauto
      rw [this]
      exact (A.inter B).union (A.compl.inter B.compl)
    Â· filter_upwards with x
      split_ifs <;> simp
  have hsum : âˆ€ s : Finset â„•, MeasureTheory.Integrable (fun x : Fin n â†’ Icc (0 : â„) 1 =>
      âˆ‘ j âˆˆ s, if (zext (fun i => (x i : â„)) (j - 1) < zext (fun i => (x i : â„)) j â†”
            zext (fun i => (x i : â„)) (j + 1) < zext (fun i => (x i : â„)) j)
        then (1 : â„) else 0) âˆ§
      âˆ« x : Fin n â†’ Icc (0 : â„) 1, (âˆ‘ j âˆˆ s, if (zext (fun i => (x i : â„)) (j - 1) < zext (fun i => (x i : â„)) j â†”
            zext (fun i => (x i : â„)) (j + 1) < zext (fun i => (x i : â„)) j)
        then (1 : â„) else 0) = âˆ‘ j âˆˆ s, âˆ« x : Fin n â†’ Icc (0 : â„) 1, (if (zext (fun i => (x i : â„)) (j - 1) < zext (fun i => (x i : â„)) j â†”
            zext (fun i => (x i : â„)) (j + 1) < zext (fun i => (x i : â„)) j)
        then (1 : â„) else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact âŸ¨(hint a).add ih.1, by rw [MeasureTheory.integral_add (hint a) ih.1, ih.2]âŸ©
  have hval : âˆ€ j âˆˆ Finset.Ioo 0 (n - 1), âˆ« x : Fin n â†’ Icc (0 : â„) 1,
      (if (zext (fun i => (x i : â„)) (j - 1) < zext (fun i => (x i : â„)) j â†”
            zext (fun i => (x i : â„)) (j + 1) < zext (fun i => (x i : â„)) j)
        then (1 : â„) else 0) = 2 / 3 := fun j hj =>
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
    (IsZigZag : {k : â„•} â†’ (Fin k â†’ â„) â†’ Prop)
    (IsZigZag_def : âˆ€ (k : â„•) [NeZero k] (y : Fin k â†’ â„),
      IsZigZag y â†” k = 1 âˆ¨ ((âˆ€ i : Fin k, i + 1 < k â†’ y (i + 1) â‰  y i)) âˆ§
        (âˆ€ i : Fin k, i + 2 < k â†’ (y (i + 2) < y (i + 1) â†” y i < y (i + 1))))
    (n : â„•)
    (hn : 2 â‰¤ n)
    (a : (Fin n â†’ Icc (0 : â„) 1) â†’ â„•)
    (ha : âˆ€ x, IsGreatest {k | âˆƒ i : Fin k â†ªo Fin n, IsZigZag ((â†‘) âˆ˜ x âˆ˜ i)} (a x)) :
    ğ”¼[(â†‘) âˆ˜ a] = putnam_2023_b3_solution n := by
  have hae : ((â†‘) âˆ˜ a : (Fin n â†’ Icc (0 : â„) 1) â†’ â„) =áµ[MeasureTheory.volume]
      (fun x => 2 + turnCount n (fun i => (x i : â„))) := by
    filter_upwards [ae_injective_vals n] with x hx
    show ((a x : â„•) : â„) = _
    exact zigzag_max IsZigZag IsZigZag_def n hn x hx (a x) (ha x)
  have h1 : âˆ« x, ((â†‘) âˆ˜ a : (Fin n â†’ Icc (0 : â„) 1) â†’ â„) x
      = âˆ« x : Fin n â†’ Icc (0 : â„) 1, (2 + turnCount n (fun i => (x i : â„))) :=
    MeasureTheory.integral_congr_ae hae
  exact h1.trans (integral_turnCount n hn)

#print axioms putnam_2023_b3
