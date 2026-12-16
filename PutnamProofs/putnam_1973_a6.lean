import Mathlib

open Nat Set MeasureTheory Topology Filter

-- Note: Uses the slope/intercept formulation of line in the plane
/--
Prove that it is impossible for seven distinct straight lines to be situated in the Euclidean plane so as to have at least six points where exactly three of these lines intersect and at least four points where exactly two of these lines interest.
-/
lemma unique_subset_iff (T : Finset (Fin 7)) (n : ℕ) (hn : 1 ≤ n) :
    (∃! S : Set (Fin 7), S.ncard = n ∧ S ⊆ (T : Set (Fin 7))) ↔ T.card = n := by
  constructor
  · rintro ⟨S, ⟨hS1, hS2⟩, huniq⟩
    have hle : n ≤ T.card := by
      rw [← hS1, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hS2 (Set.toFinite _)
    by_contra hne
    have hlt : n < T.card := by omega
    obtain ⟨A, hA1, hA2⟩ := Finset.exists_subset_card_eq hle
    have key : ∀ B : Finset (Fin 7), B ⊆ T → B.card = n → (B : Set (Fin 7)) = S :=
      fun B hB hc => huniq _ ⟨by rw [Set.ncard_coe_finset, hc], Finset.coe_subset.2 hB⟩
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < A.card)
    have hns : ¬ T ⊆ A := fun h => by
      have := Finset.card_le_card h
      omega
    obtain ⟨b, hb, hbA⟩ := Finset.not_subset.1 hns
    have hc : (insert b (A.erase a)).card = n := by
      rw [Finset.card_insert_of_notMem (fun h => hbA (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem ha]
      omega
    have hsub : insert b (A.erase a) ⊆ T :=
      Finset.insert_subset hb ((Finset.erase_subset _ _).trans hA1)
    have h1 := key _ hsub hc
    have h2 := key _ hA1 hA2
    have h3 : insert b (A.erase a) = A := Finset.coe_injective (h1.trans h2.symm)
    exact hbA (h3 ▸ Finset.mem_insert_self b _)
  · intro h
    refine ⟨(T : Set (Fin 7)), ⟨by rw [Set.ncard_coe_finset, h], subset_rfl⟩, ?_⟩
    rintro S ⟨h1, h2⟩
    exact Set.eq_of_subset_of_ncard_le h2 (by rw [Set.ncard_coe_finset, h, h1]) (Set.toFinite _)

lemma point_iff (lines : Fin 7 → ℝ × ℝ) (p : ℝ × ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (∃! S : Set (Fin 7), S.ncard = n ∧
        p ∈ ⋂ i ∈ S, {pts : ℝ × ℝ | pts.2 = (lines i).1 * pts.1 + (lines i).2}) ↔
      (Finset.univ.filter (fun i => p.2 = (lines i).1 * p.1 + (lines i).2)).card = n := by
  have key : ∀ S : Set (Fin 7),
      (p ∈ ⋂ i ∈ S, {pts : ℝ × ℝ | pts.2 = (lines i).1 * pts.1 + (lines i).2}) ↔
      S ⊆ ((Finset.univ.filter (fun i => p.2 = (lines i).1 * p.1 + (lines i).2) :
        Finset (Fin 7)) : Set (Fin 7)) := by
    intro S
    simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.subset_def, Finset.coe_filter,
      Finset.mem_univ, true_and]
  simp only [key]
  exact unique_subset_iff _ n hn

lemma inter_le_one (lines : Fin 7 → ℝ × ℝ)
    (hd : ∀ i j : Fin 7, i ≠ j → lines i ≠ lines j) (p q : ℝ × ℝ) (hpq : p ≠ q) :
    ((Finset.univ.filter (fun i => p.2 = (lines i).1 * p.1 + (lines i).2)) ∩
      (Finset.univ.filter (fun i => q.2 = (lines i).1 * q.1 + (lines i).2))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  obtain ⟨hip, hiq⟩ := hi
  obtain ⟨hjp, hjq⟩ := hj
  by_contra hij
  apply hd i j hij
  have h1 : p.1 ≠ q.1 := by
    intro h
    apply hpq
    apply Prod.ext h
    rw [hip, hiq, h]
  have h2 : ((lines i).1 - (lines j).1) * (p.1 - q.1) = 0 := by
    linear_combination -hip + hiq + hjp - hjq
  have h3 : (lines i).1 = (lines j).1 := by
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · exact absurd (sub_eq_zero.mp h) h1
  apply Prod.ext h3
  rw [h3] at hip
  linarith

lemma pair_count {α : Type*} [DecidableEq α] (f : α → Finset (Fin 7))
    (hf : ∀ p q, p ≠ q → (f p ∩ f q).card ≤ 1) (A B : Finset α)
    (hA : ∀ p ∈ A, (f p).card = 3) (hB : ∀ p ∈ B, (f p).card = 2) :
    3 * A.card + B.card ≤ 21 := by
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have h1 := hA p hp
    have h2 := hB p hq
    omega
  have hdisj : ((A ∪ B : Finset α) : Set α).PairwiseDisjoint
      (fun p => (f p).powersetCard 2) := by
    intro p _ q _ hpq
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs ht
    rw [Finset.mem_powersetCard] at hs ht
    have := Finset.card_le_card (Finset.subset_inter hs.1 ht.1)
    have := hf p q hpq
    omega
  have hcard := Finset.card_biUnion hdisj
  have hsub : (A ∪ B).biUnion (fun p => (f p).powersetCard 2)
      ⊆ (Finset.univ : Finset (Fin 7)).powersetCard 2 := by
    intro s hs
    rw [Finset.mem_biUnion] at hs
    obtain ⟨p, _, hp⟩ := hs
    rw [Finset.mem_powersetCard] at hp ⊢
    exact ⟨Finset.subset_univ _, hp.2⟩
  have hle := Finset.card_le_card hsub
  rw [hcard, Finset.sum_union hAB, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin] at hle
  have e1 : ∑ p ∈ A, ((f p).powersetCard 2).card = ∑ p ∈ A, 3 :=
    Finset.sum_congr rfl (fun p hp => by
      rw [Finset.card_powersetCard, hA p hp]; decide)
  have e2 : ∑ p ∈ B, ((f p).powersetCard 2).card = ∑ p ∈ B, 1 :=
    Finset.sum_congr rfl (fun p hp => by
      rw [Finset.card_powersetCard, hB p hp]; decide)
  rw [e1, e2] at hle
  simp only [Finset.sum_const, smul_eq_mul] at hle
  have : Nat.choose 7 2 = 21 := by decide
  omega

theorem putnam_1973_a6
    (nint : ℕ → (Fin 7 → (ℝ × ℝ)) → ℕ)
    (h_nint : nint = fun n lines => {p : ℝ × ℝ | ∃! S : Set (Fin 7), S.ncard = n ∧ p ∈ ⋂ i ∈ S, {pts | pts.2 = (lines i).1 * pts.1 + (lines i).2}}.ncard)
    : ¬ ∃ lines : Fin 7 → (ℝ × ℝ), (∀ i j : Fin 7, i ≠ j → lines i ≠ lines j) ∧ nint 3 lines ≥ 6 ∧ nint 2 lines ≥ 4 := by
  classical
  rintro ⟨lines, hd, h3, h2⟩
  subst h_nint
  have hS : ∀ n, 1 ≤ n →
      {p : ℝ × ℝ | ∃! S : Set (Fin 7), S.ncard = n ∧
        p ∈ ⋂ i ∈ S, {pts : ℝ × ℝ | pts.2 = (lines i).1 * pts.1 + (lines i).2}} =
      {p : ℝ × ℝ | (Finset.univ.filter
        (fun i => p.2 = (lines i).1 * p.1 + (lines i).2)).card = n} :=
    fun n hn => Set.ext fun p => point_iff lines p n hn
  have h3' : ({p : ℝ × ℝ | (Finset.univ.filter
      (fun i => p.2 = (lines i).1 * p.1 + (lines i).2)).card = 3}).ncard ≥ 6 := by
    rw [← hS 3 (by norm_num)]; exact h3
  have h2' : ({p : ℝ × ℝ | (Finset.univ.filter
      (fun i => p.2 = (lines i).1 * p.1 + (lines i).2)).card = 2}).ncard ≥ 4 := by
    rw [← hS 2 (by norm_num)]; exact h2
  have hfin3 := Set.finite_of_ncard_ne_zero (show ({p : ℝ × ℝ | (Finset.univ.filter
      (fun i => p.2 = (lines i).1 * p.1 + (lines i).2)).card = 3}).ncard ≠ 0 by omega)
  have hfin2 := Set.finite_of_ncard_ne_zero (show ({p : ℝ × ℝ | (Finset.univ.filter
      (fun i => p.2 = (lines i).1 * p.1 + (lines i).2)).card = 2}).ncard ≠ 0 by omega)
  have key := pair_count
    (fun p : ℝ × ℝ => Finset.univ.filter (fun i => p.2 = (lines i).1 * p.1 + (lines i).2))
    (fun p q hpq => inter_le_one lines hd p q hpq)
    hfin3.toFinset hfin2.toFinset
    (fun p hp => by simpa using hp) (fun p hp => by simpa using hp)
  rw [← Set.ncard_eq_toFinset_card _ hfin3, ← Set.ncard_eq_toFinset_card _ hfin2] at key
  omega

#print axioms putnam_1973_a6
