import Mathlib

open Set
open scoped Nat

-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2007_a3_solution : ℕ → ℚ := fun k ↦ (k)! * (k + 1)! / ((3 * k + 1) * (2 * k)!)
/--
Let $k$ be a positive integer. Suppose that the integers $1, 2, 3, \dots, 3k+1$ are written down in random order. What is the probability that at no time during this process, the sum of the integers that have been written up to that time is a positive integer divisible by $3$? Your answer should be in closed form, but may include factorials.
-/
lemma perms_ncard_eq (k : ℕ) (perms : Set (Fin (3 * k + 1) → ℤ))
    (hperms : perms = {f : Fin (3 * k + 1) → ℤ | ∀ y ∈ Icc 1 (3 * k + 1), ∃! x : Fin (3 * k + 1), f x = y}) :
    perms.ncard = (3 * k + 1)! := by
  subst hperms
  have key : ∀ n : ℕ, {f : Fin n → ℤ | ∀ y ∈ Icc 1 n, ∃! x : Fin n, f x = y}.ncard = n ! := by
    intro n
    have h : {f : Fin n → ℤ | ∀ y ∈ Icc 1 n, ∃! x : Fin n, f x = y}
        = Set.range (fun (e : Equiv.Perm (Fin n)) (x : Fin n) => ((e x : ℕ) : ℤ) + 1) := by
      ext f
      simp only [mem_setOf_eq, mem_range]
      constructor
      · intro hf
        have hg : ∀ i : Fin n, ∃! x, f x = ((i.val + 1 : ℕ) : ℤ) :=
          fun i => hf _ (mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩)
        choose g hg1 using fun i => (hg i).exists
        have ginj : Function.Injective g := by
          intro a b hab
          have := hg1 a
          rw [hab, hg1 b] at this
          apply Fin.ext
          omega
        let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp ginj)
        refine ⟨e.symm, funext fun x => ?_⟩
        have h1 : g (e.symm x) = x := e.apply_symm_apply x
        have h2 := hg1 (e.symm x)
        rw [h1] at h2
        rw [h2]
        push_cast
        ring
      · rintro ⟨e, rfl⟩ y hy
        rw [mem_Icc] at hy
        obtain ⟨h1, h2⟩ := hy
        refine ⟨e.symm ⟨y - 1, by omega⟩, ?_, ?_⟩
        · show ((e (e.symm ⟨y - 1, by omega⟩) : ℕ) : ℤ) + 1 = (y : ℤ)
          rw [Equiv.apply_symm_apply]
          show ((y - 1 : ℕ) : ℤ) + 1 = (y : ℤ)
          omega
        · intro x hx
          have hx' : ((e x : ℕ) : ℤ) + 1 = (y : ℤ) := hx
          apply e.injective
          rw [Equiv.apply_symm_apply]
          apply Fin.ext
          show (e x : ℕ) = y - 1
          omega
    have hinj : Function.Injective
        (fun (e : Equiv.Perm (Fin n)) (x : Fin n) => ((e x : ℕ) : ℤ) + 1) := by
      intro a b hab
      apply Equiv.ext
      intro x
      have : ((a x : ℕ) : ℤ) + 1 = ((b x : ℕ) : ℤ) + 1 := congrFun hab x
      apply Fin.ext
      omega
    rw [h, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj,
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  exact key _

lemma good_ncard_eq_list_count (k : ℕ)
    (perms : Set (Fin (3 * k + 1) → ℤ))
    (goodperms : Set (Fin (3 * k + 1) → ℤ))
    (hgoodperms : goodperms = {f ∈ perms | ¬∃ j : Fin (3 * k + 1), 3 ∣ ∑ i : Fin (3 * k + 1), ite (i ≤ j) (f i) 0})
    (hperms : perms = {f : Fin (3 * k + 1) → ℤ | ∀ y ∈ Icc 1 (3 * k + 1), ∃! x : Fin (3 * k + 1), f x = y}) :
    goodperms.ncard =
      ((List.range (3 * k + 1)).map (fun i : ℕ => (i : ℤ) + 1)).permutations.countP
        (fun l => (List.range l.length).all (fun j => (l.take (j + 1)).sum % 3 != 0)) := by
  obtain ⟨p, hp⟩ : ∃ p : List ℤ → Bool, p = fun l => (List.range l.length).all (fun j => (l.take (j + 1)).sum % 3 != 0) := ⟨_, rfl⟩
  rw [← hp]
  obtain ⟨L, hL⟩ : ∃ L : List ℤ, L = (List.range (3 * k + 1)).map (fun i : ℕ => (i : ℤ) + 1) := ⟨_, rfl⟩
  rw [← hL]
  have hLlen : L.length = 3 * k + 1 := by simp [hL]
  have hLnd : L.Nodup := by
    rw [hL]
    exact List.nodup_range.map (fun a b h => by simpa using h)
  have hLmem : ∀ z : ℤ, z ∈ L ↔ 1 ≤ z ∧ z ≤ 3 * (k : ℤ) + 1 := by
    intro z
    rw [hL]
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨(z - 1).toNat, by omega, by omega⟩
  have hpm : ∀ f, f ∈ perms ↔ ∀ z : ℤ, 1 ≤ z → z ≤ 3 * (k : ℤ) + 1 → ∃! x, f x = z := by
    intro f
    rw [hperms]
    simp only [mem_setOf_eq, mem_Icc]
    constructor
    · intro h z h1 h2
      obtain ⟨y, rfl⟩ : ∃ y : ℕ, (y : ℤ) = z := ⟨z.toNat, by omega⟩
      exact h y ⟨by omega, by omega⟩
    · intro h y hy
      obtain ⟨hy1, hy2⟩ := hy
      apply h <;> omega
  have h3 : ∀ f, f ∈ perms ↔ (List.ofFn f).Perm L := by
    intro f
    rw [hpm]
    constructor
    · intro h
      have hsub : L ⊆ List.ofFn f := by
        intro z hz
        have hz' := (hLmem z).1 hz
        obtain ⟨x, hx, -⟩ := h z hz'.1 hz'.2
        exact List.mem_ofFn.2 ⟨x, hx⟩
      exact ((hLnd.subperm hsub).perm_of_length_le (by simp [hLlen])).symm
    · intro h z h1 h2
      have hinj : Function.Injective f := List.nodup_ofFn.1 (h.nodup_iff.2 hLnd)
      obtain ⟨x, hx⟩ := List.mem_ofFn.1 (h.mem_iff.2 ((hLmem z).2 ⟨h1, h2⟩))
      exact ⟨x, hx, fun x' hx' => hinj (hx'.trans hx.symm)⟩
  have key : ∀ (n : ℕ) (f : Fin n → ℤ) (m : ℕ), m ≤ n →
      ((List.ofFn f).take m).sum = ∑ i : Fin n, if i.val < m then f i else 0 := by
    intro n f m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.sum_take_succ _ _ (by simp; omega), ih (by omega)]
      have : ∀ i : Fin n, (if i.val < m + 1 then f i else 0) = (if i.val < m then f i else 0) + (if i = ⟨m, by omega⟩ then f i else 0) := by
        intro i
        by_cases h : i = ⟨m, by omega⟩
        · subst h; simp
        · have : i.val ≠ m := fun e => h (Fin.ext e)
          rw [if_neg h, add_zero]
          by_cases h2 : i.val < m
          · rw [if_pos h2, if_pos (by omega)]
          · rw [if_neg h2, if_neg (by omega)]
      rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), List.getElem_ofFn]
  have hsum : ∀ (f : Fin (3 * k + 1) → ℤ) (j : Fin (3 * k + 1)),
      (∑ i : Fin (3 * k + 1), ite (i ≤ j) (f i) 0) = ((List.ofFn f).take (j.val + 1)).sum := by
    intro f j
    rw [key _ f (j.val + 1) (by omega)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : i ≤ j
    · have h' := Fin.le_def.1 h
      rw [if_pos h, if_pos (by omega)]
    · have h' := mt Fin.le_def.2 h
      rw [if_neg h, if_neg (by omega)]
  have h4 : ∀ f : Fin (3 * k + 1) → ℤ, (¬∃ j : Fin (3 * k + 1), 3 ∣ ∑ i : Fin (3 * k + 1), ite (i ≤ j) (f i) 0) ↔ p (List.ofFn f) = true := by
    intro f
    rw [hp]
    simp only [List.all_eq_true, List.mem_range, List.length_ofFn, bne_iff_ne, ne_eq]
    constructor
    · intro h j hj hc
      refine h ⟨⟨j, hj⟩, ?_⟩
      rw [hsum f ⟨j, hj⟩]
      exact Int.dvd_of_emod_eq_zero hc
    · rintro h ⟨j, hd⟩
      rw [hsum f j] at hd
      exact h j.val j.isLt (Int.emod_eq_zero_of_dvd hd)
  have aux : ∀ (n : ℕ) (l : List ℤ), l.length = n → ∃ f : Fin n → ℤ, List.ofFn f = l := by
    intro n l h
    subst h
    exact ⟨l.get, List.ofFn_get l⟩
  have himg : List.ofFn '' goodperms = ↑(L.permutations.filter p).toFinset := by
    ext l
    simp only [Set.mem_image, Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_permutations]
    constructor
    · rintro ⟨f, hf, rfl⟩
      rw [hgoodperms] at hf
      exact ⟨(h3 f).1 hf.1, (h4 f).1 hf.2⟩
    · rintro ⟨hl, hpl⟩
      obtain ⟨f, rfl⟩ := aux (3 * k + 1) l (hl.length_eq.trans hLlen)
      exact ⟨f, by rw [hgoodperms]; exact ⟨(h3 f).2 hl, (h4 f).2 hpl⟩, rfl⟩
  rw [← Set.ncard_image_of_injective _ List.ofFn_injective, himg, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup ((List.nodup_permutations L hLnd).filter _),
    List.countP_eq_length_filter]
def Gpre : ℤ → List ℤ → Prop
  | _, [] => True
  | s, a :: t => (s + a) % 3 ≠ 0 ∧ Gpre (s + a) t

lemma Gpre_take (l : List ℤ) : ∀ s : ℤ,
    (∀ j < l.length, (s + (l.take (j + 1)).sum) % 3 ≠ 0) ↔ Gpre s l := by
  induction l with
  | nil => intro s; simp [Gpre]
  | cons a t ih =>
    intro s
    rw [Gpre, ← ih]
    constructor
    · intro h
      refine ⟨by simpa using h 0 (by simp), fun j hj => ?_⟩
      have := h (j + 1) (by simpa using hj)
      simpa [add_assoc] using this
    · rintro ⟨h0, h1⟩ j hj
      cases j with
      | zero => simpa using h0
      | succ j =>
        have := h1 j (by simpa using hj)
        simpa [add_assoc] using this

lemma Gpre_congr (m : List ℤ) : ∀ s s' : ℤ, s % 3 = s' % 3 →
    (Gpre s m ↔ Gpre s' (m.map (· % 3))) := by
  induction m with
  | nil => intro s s' _; simp [Gpre]
  | cons a t ih =>
    intro s s' h
    have h' : (s + a) % 3 = (s' + a % 3) % 3 := by omega
    simp only [List.map_cons, Gpre]
    rw [h', ih _ _ h']

lemma Gpre_mod (s s' : ℤ) (h : s % 3 = s' % 3) (m : List ℤ) : Gpre s m ↔ Gpre s' m := by
  induction m generalizing s s' with
  | nil => simp [Gpre]
  | cons a t ih =>
    have h' : (s + a) % 3 = (s' + a) % 3 := by omega
    simp only [Gpre]
    rw [h', ih _ _ h']

lemma Gpre_filter (m : List ℤ) (hm : ∀ x ∈ m, x = 0 ∨ x = 1 ∨ x = 2) :
    ∀ s : ℤ, s % 3 ≠ 0 → (Gpre s m ↔ Gpre s (m.filter (· != 0))) := by
  induction m with
  | nil => intro s _; simp
  | cons a t ih =>
    have ht : ∀ x ∈ t, x = 0 ∨ x = 1 ∨ x = 2 := fun x hx => hm x (List.mem_cons_of_mem _ hx)
    intro s hs
    by_cases h : a = 0
    · subst h
      rw [Gpre, add_zero, List.filter_cons_of_neg (by simp), ← ih ht s hs]
      exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
    · rw [List.filter_cons_of_pos (by simpa using h), Gpre, Gpre]
      exact and_congr_right (fun h' => ih ht _ h')

lemma Gpre_bounds (m : List ℤ) (hm : ∀ x ∈ m, x = 1 ∨ x = 2) :
    (Gpre 1 m → m.count 2 ≤ m.count 1 ∧ m.count 1 ≤ m.count 2 + 1) ∧
    (Gpre 2 m → m.count 1 ≤ m.count 2 ∧ m.count 2 ≤ m.count 1 + 1) := by
  induction m with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    rcases hm a List.mem_cons_self with rfl | rfl
    · constructor
      · intro h
        rw [Gpre] at h
        have := ih2 ((Gpre_mod _ 2 (by norm_num) t).1 h.2)
        simp [List.count_cons]
        omega
      · intro h
        rw [Gpre] at h
        exact absurd (by norm_num) h.1
    · constructor
      · intro h
        rw [Gpre] at h
        exact absurd (by norm_num) h.1
      · intro h
        rw [Gpre] at h
        have := ih1 ((Gpre_mod _ 1 (by norm_num) t).1 h.2)
        simp [List.count_cons]
        omega

lemma Gpre_exact (n : ℕ) : ∀ m : List ℤ, (∀ x ∈ m, x = 1 ∨ x = 2) → Gpre 1 m →
    m.count 1 = n → m.count 2 = n → m = (List.replicate n [1, 2]).flatten := by
  induction n with
  | zero =>
    intro m hm _ h1 h2
    cases m with
    | nil => simp
    | cons a t =>
      rcases hm a List.mem_cons_self with rfl | rfl
      · simp at h1
      · simp at h2
  | succ n ih =>
    intro m hm hg h1 h2
    cases m with
    | nil => simp at h1
    | cons a t =>
      rw [Gpre] at hg
      rcases hm a List.mem_cons_self with rfl | rfl
      · have hg2 := (Gpre_mod _ 2 (by norm_num) t).1 hg.2
        cases t with
        | nil => simp at h2
        | cons b u =>
          rw [Gpre] at hg2
          rcases hm b (by simp) with rfl | rfl
          · exact absurd (by norm_num) hg2.1
          · have hu : ∀ x ∈ u, x = 1 ∨ x = 2 := fun x hx => hm x (by simp [hx])
            simp [List.count_cons] at h1 h2
            have := ih u hu ((Gpre_mod _ 1 (by norm_num) u).1 hg2.2) (by omega) (by omega)
            rw [List.replicate_succ, List.flatten_cons, ← this]
            rfl
      · exact absurd (by norm_num) hg.1

lemma Gpre_pat (n : ℕ) : Gpre 1 (List.replicate n ([1, 2] : List ℤ)).flatten := by
  induction n with
  | zero => simp [Gpre]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    show Gpre 1 (1 :: 2 :: (List.replicate n ([1, 2] : List ℤ)).flatten)
    rw [Gpre, Gpre]
    exact ⟨by norm_num, by norm_num, (Gpre_mod _ _ (by norm_num) _).1 ih⟩

lemma Gpre_final (k : ℕ) (m : List ℤ) (hm : ∀ x ∈ m, x = 1 ∨ x = 2)
    (h1 : m.count 1 = k + 1) (h2 : m.count 2 = k) :
    Gpre 0 m ↔ m = 1 :: (List.replicate k [1, 2]).flatten := by
  constructor
  · intro h
    cases m with
    | nil => simp at h1
    | cons a t =>
      have ht : ∀ x ∈ t, x = 1 ∨ x = 2 := fun x hx => hm x (List.mem_cons_of_mem _ hx)
      rw [Gpre] at h
      rcases hm a List.mem_cons_self with rfl | rfl
      · have hg := (Gpre_mod _ 1 (by norm_num) t).1 h.2
        simp [List.count_cons] at h1 h2
        rw [← Gpre_exact k t ht hg (by omega) (by omega)]
      · have hg := (Gpre_mod _ 2 (by norm_num) t).1 h.2
        have := (Gpre_bounds t ht).2 hg
        simp [List.count_cons] at h1 h2
        omega
  · rintro rfl
    rw [Gpre]
    exact ⟨by norm_num, (Gpre_mod _ _ (by norm_num) _).1 (Gpre_pat k)⟩

lemma Gpre_cnt (k : ℕ) :
    ((List.range (3 * k + 1)).map (fun i : ℕ => ((i : ℤ) + 1) % 3)).count 1 = k + 1 ∧
    ((List.range (3 * k + 1)).map (fun i : ℕ => ((i : ℤ) + 1) % 3)).count 2 = k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have e : 3 * (k + 1) + 1 = 3 * k + 1 + 1 + 1 + 1 := by ring
    rw [e, List.range_succ, List.range_succ, List.range_succ]
    have e1 : (((3 * k + 1 : ℕ) : ℤ) + 1) % 3 = 2 := by push_cast; omega
    have e2 : (((3 * k + 1 + 1 : ℕ) : ℤ) + 1) % 3 = 0 := by push_cast; omega
    have e3 : (((3 * k + 1 + 1 + 1 : ℕ) : ℤ) + 1) % 3 = 1 := by push_cast; omega
    simp only [List.map_append, List.map_cons, List.map_nil, List.count_append, e1, e2, e3,
      ih.1, ih.2]
    simp

lemma good_list_iff_pattern (k : ℕ) (l : List ℤ)
    (hl : l ∈ ((List.range (3 * k + 1)).map (fun i : ℕ => (i : ℤ) + 1)).permutations) :
    (List.range l.length).all (fun j => (l.take (j + 1)).sum % 3 != 0) = true ↔
      (Option.map (· % 3) l.head? ≠ some 0 ∧
        (l.map (· % 3)).filter (· != 0) = 1 :: (List.replicate k [1, 2]).flatten) := by
  have hp := List.mem_permutations.1 hl
  have hlen : l.length = 3 * k + 1 := by simp [hp.length_eq]
  have h1 : (List.range l.length).all (fun j => (l.take (j + 1)).sum % 3 != 0) = true
      ↔ Gpre 0 l := by
    rw [← Gpre_take l 0, List.all_eq_true]
    simp only [List.mem_range, bne_iff_ne, zero_add]
  have hr : ∀ x ∈ l.map (· % 3), x = 0 ∨ x = 1 ∨ x = 2 := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    omega
  have hc1 : ((l.map (· % 3)).filter (· != 0)).count 1 = k + 1 := by
    rw [List.count_filter (by decide), (hp.map _).count_eq, List.map_map]
    exact (Gpre_cnt k).1
  have hc2 : ((l.map (· % 3)).filter (· != 0)).count 2 = k := by
    rw [List.count_filter (by decide), (hp.map _).count_eq, List.map_map]
    exact (Gpre_cnt k).2
  have hrl : (l.map (· % 3)).length = 3 * k + 1 := by rw [List.length_map, hlen]
  rw [h1, Gpre_congr l 0 0 rfl, ← List.head?_map]
  generalize l.map (· % 3) = r at *
  cases r with
  | nil => simp at hrl
  | cons a t =>
    have ht : ∀ x ∈ t, x = 0 ∨ x = 1 ∨ x = 2 := fun x hx => hr x (List.mem_cons_of_mem _ hx)
    rw [List.head?_cons]
    by_cases h : a = 0
    · subst h
      simp [Gpre]
    · have key : Gpre 0 (a :: t) ↔ Gpre 0 ((a :: t).filter (· != 0)) := by
        rw [List.filter_cons_of_pos (by simpa using h), Gpre, Gpre]
        exact and_congr_right (fun h' => Gpre_filter t ht _ h')
      have hm : ∀ x ∈ (a :: t).filter (· != 0), x = 1 ∨ x = 2 := by
        intro x hx
        rw [List.mem_filter] at hx
        have h0 : x ≠ 0 := by simpa using hx.2
        rcases hr x hx.1 with h' | h' | h'
        · exact absurd h' h0
        · exact Or.inl h'
        · exact Or.inr h'
      rw [key, Gpre_final k _ hm hc1 hc2]
      simp [h]

def resF (s : Finset ℤ) : List ℤ → Finset (List ℤ)
  | [] => if s = ∅ then {[]} else ∅
  | b :: r => (s.filter (fun x => x % 3 = b)).biUnion (fun x => (resF (s.erase x) r).image (x :: ·))

lemma mem_resF (r : List ℤ) : ∀ (s : Finset ℤ) (l : List ℤ),
    l ∈ resF s r ↔ l.Nodup ∧ l.toFinset = s ∧ l.map (· % 3) = r := by
  induction r with
  | nil =>
    intro s l
    simp only [resF]
    split_ifs with h
    · subst h
      simp only [Finset.mem_singleton, List.map_eq_nil_iff]
      constructor
      · rintro rfl; simp
      · exact fun h => h.2.2
    · simp only [Finset.notMem_empty, false_iff, List.map_eq_nil_iff]
      rintro ⟨-, h2, rfl⟩
      exact h (by simpa using h2.symm)
  | cons b r ih =>
    intro s l
    simp only [resF, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, ih]
    constructor
    · rintro ⟨x, ⟨hx, hxb⟩, l', ⟨h1, h2, h3⟩, rfl⟩
      have hxl : x ∉ l' := by
        intro h
        have : x ∈ l'.toFinset := List.mem_toFinset.2 h
        rw [h2] at this
        simp at this
      refine ⟨List.nodup_cons.2 ⟨hxl, h1⟩, ?_, by simp [hxb, h3]⟩
      rw [List.toFinset_cons, h2, Finset.insert_erase hx]
    · rintro ⟨h1, h2, h3⟩
      cases l with
      | nil => simp at h3
      | cons x l' =>
        rw [List.map_cons, List.cons.injEq] at h3
        rw [List.nodup_cons] at h1
        rw [List.toFinset_cons] at h2
        refine ⟨x, ⟨by rw [← h2]; simp, h3.1⟩, l', ⟨h1.2, ?_, h3.2⟩, rfl⟩
        rw [← h2, Finset.erase_insert (by simpa using h1.1)]

lemma card_resF (T : Finset ℤ) (r : List ℤ) : ∀ (s : Finset ℤ), (∀ b ∈ r, b ∈ T) →
    (∀ b : ℤ, (s.filter (fun x => x % 3 = b)).card = r.count b) →
    (resF s r).card = ∏ b ∈ T, (r.count b)! := by
  induction r with
  | nil =>
    intro s _ h
    have : s = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have := h (x % 3)
      rw [List.count_nil, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
      exact this hx rfl
    simp [resF, this]
  | cons b r ih =>
    intro s hT h
    rw [resF, Finset.card_biUnion]
    · have : ∀ x ∈ s.filter (fun x => x % 3 = b),
          ((resF (s.erase x) r).image (x :: ·)).card = ∏ b' ∈ T, (r.count b')! := by
        intro x hx
        rw [Finset.card_image_of_injective _ (List.cons_injective)]
        apply ih _ (fun c hc => hT c (List.mem_cons_of_mem _ hc))
        intro b'
        rw [Finset.filter_erase]
        rw [Finset.mem_filter] at hx
        have hb' := h b'
        rw [List.count_cons] at hb'
        by_cases hbb : b = b'
        · subst hbb
          rw [Finset.card_erase_of_mem (Finset.mem_filter.2 hx), hb']
          simp
        · rw [Finset.erase_eq_of_notMem, hb']
          · simp [hbb]
          · simp only [Finset.mem_filter, not_and]
            intro _ h'
            exact hbb (hx.2.symm.trans h')
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, h b]
      have hb : b ∈ T := hT b List.mem_cons_self
      rw [← Finset.mul_prod_erase T _ hb, ← Finset.mul_prod_erase T (fun b' => ((b :: r).count b')!) hb]
      have e : ∏ x ∈ T.erase b, ((b :: r).count x)! = ∏ x ∈ T.erase b, (r.count x)! := by
        apply Finset.prod_congr rfl
        intro y hy
        rw [List.count_cons_of_ne (Finset.ne_of_mem_erase hy).symm]
      rw [e, List.count_cons_self, Nat.factorial_succ, mul_assoc]
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro l hl hl'
      simp only [Finset.mem_image] at hl hl'
      obtain ⟨a, _, rfl⟩ := hl
      obtain ⟨a', _, ha'⟩ := hl'
      exact hxy (List.cons.inj ha').1.symm

def patG : ℕ → List ℤ → Finset (List ℤ)
  | 0, t => {t}
  | z+1, [] => {List.replicate (z+1) 0}
  | z+1, a :: t => (patG z (a :: t)).image (0 :: ·) ∪ (patG (z+1) t).image (a :: ·)

lemma mem_patG (z : ℕ) (t : List ℤ) (ht : ∀ a ∈ t, a ≠ 0) (r : List ℤ) :
    r ∈ patG z t ↔ r.count 0 = z ∧ r.filter (· != 0) = t := by
  induction z, t using patG.induct generalizing r with
  | case1 t =>
    rw [patG, Finset.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨List.count_eq_zero.2 (fun h => ht 0 h rfl), ?_⟩
      rw [List.filter_eq_self]
      intro a ha; simpa using ht a ha
    · rintro ⟨h1, h2⟩
      rw [← h2, eq_comm, List.filter_eq_self]
      intro a ha
      have := List.count_eq_zero.1 h1
      simp only [bne_iff_ne, ne_eq]
      rintro rfl; exact this ha
  | case2 z =>
    rw [patG, Finset.mem_singleton]
    constructor
    · rintro rfl
      simp
    · rintro ⟨h1, h2⟩
      have h0 : ∀ b ∈ r, b = 0 := by
        intro b hb
        by_contra hne
        have : b ∈ r.filter (· != 0) := List.mem_filter.2 ⟨hb, by simpa using hne⟩
        rw [h2] at this; simp at this
      have hr : r = List.replicate r.length 0 := List.eq_replicate_iff.2 ⟨rfl, h0⟩
      rw [hr, List.count_replicate_self] at h1
      rw [hr, h1]
  | case3 z a t ih1 ih2 =>
    have ha : a ≠ 0 := ht a List.mem_cons_self
    have ht' : ∀ b ∈ t, b ≠ 0 := fun b hb => ht b (List.mem_cons_of_mem _ hb)
    simp only [patG, Finset.mem_union, Finset.mem_image, ih1 ht, ih2 ht']
    cases r with
    | nil => simp
    | cons x r =>
      by_cases hx : x = 0
      · subst hx
        simp [ha, ha.symm]
      · simp only [List.cons.injEq, List.count_cons_of_ne hx, List.filter_cons, bne_iff_ne, ne_eq, hx, not_false_iff, if_true]
        constructor
        · rintro (⟨l, _, h0, _⟩ | ⟨l, ⟨h1, h2⟩, rfl, rfl⟩)
          · exact absurd h0.symm hx
          · exact ⟨h1, rfl, h2⟩
        · rintro ⟨h1, rfl, h2⟩
          exact Or.inr ⟨r, ⟨h1, h2⟩, rfl, rfl⟩

lemma card_patG (z : ℕ) (t : List ℤ) (ht : ∀ a ∈ t, a ≠ 0) :
    (patG z t).card = (z + t.length).choose z := by
  induction z, t using patG.induct with
  | case1 t => simp [patG]
  | case2 z => simp [patG]
  | case3 z a t ih1 ih2 =>
    have ha : a ≠ 0 := ht a List.mem_cons_self
    have ht' : ∀ b ∈ t, b ≠ 0 := fun b hb => ht b (List.mem_cons_of_mem _ hb)
    rw [patG, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ List.cons_injective, Finset.card_image_of_injective _ List.cons_injective, ih1 ht, ih2 ht']
    · simp only [List.length_cons]
      have e1 : z + 1 + (t.length + 1) = (z + (t.length + 1)) + 1 := by omega
      have e2 : z + 1 + t.length = z + (t.length + 1) := by omega
      rw [e1, e2, Nat.choose_succ_succ']
    · rw [Finset.disjoint_left]
      intro l hl hl'
      simp only [Finset.mem_image] at hl hl'
      obtain ⟨p, _, rfl⟩ := hl
      obtain ⟨q, _, hq⟩ := hl'
      exact ha (List.cons.inj hq).1

lemma resL (k : ℕ) (b : ℤ) :
    (((List.range (3 * k + 1)).map (fun i : ℕ => (i : ℤ) + 1)).map (· % 3)).count b
      = if b = 0 then k else if b = 1 then k+1 else if b = 2 then k else 0 := by
  induction k with
  | zero =>
    rw [show ((List.range (3 * 0 + 1)).map (fun i : ℕ => (i : ℤ) + 1)).map (· % 3) = [1] by decide]
    simp only [List.count_singleton, beq_iff_eq]
    split_ifs <;> omega
  | succ n ih =>
    have e : 3 * (n+1) + 1 = 3 * n + 1 + 1 + 1 + 1 := by ring
    rw [e, List.range_succ, List.range_succ, List.range_succ]
    simp only [List.map_append, List.count_append, ih, List.map_cons, List.map_nil]
    have h1 : (((3 * n + 1 : ℕ) : ℤ) + 1) % 3 = 2 := by push_cast; omega
    have h2 : (((3 * n + 1 + 1 : ℕ) : ℤ) + 1) % 3 = 0 := by push_cast; omega
    have h3 : (((3 * n + 1 + 1 + 1: ℕ) : ℤ) + 1) % 3 = 1 := by push_cast; omega
    rw [h1, h2, h3]
    simp only [List.count_singleton, beq_iff_eq]
    split_ifs <;> omega

lemma countT (k : ℕ) (b : ℤ) : ((List.replicate k [(1:ℤ), 2]).flatten).count b
    = if b = 1 then k else if b = 2 then k else 0 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.count_append, ih]
    simp only [List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega

lemma list_count_eq (k : ℕ) :
    ((List.range (3 * k + 1)).map (fun i : ℕ => (i : ℤ) + 1)).permutations.countP
        (fun l => (List.range l.length).all (fun j => (l.take (j + 1)).sum % 3 != 0)) =
      (3 * k).descFactorial k * k ! * (k + 1)! := by
  have hpat := good_list_iff_pattern k
  have hres := resL k
  generalize hL : (List.range (3 * k + 1)).map (fun i : ℕ => (i : ℤ) + 1) = L at *
  have hnd : L.Nodup := by
    rw [← hL]
    exact List.nodup_range.map (fun a b h => by simpa using h)
  have hT := countT k
  have hlen : ((List.replicate k [(1:ℤ), 2]).flatten).length = 2 * k := by
    simp [List.length_flatten, mul_comm]
  generalize hR : (List.replicate k [(1:ℤ), 2]).flatten = R at *
  have hR0 : ∀ a ∈ R, a ≠ 0 := by
    intro a ha h
    subst h
    have := hT 0
    rw [if_neg (by norm_num), if_neg (by norm_num)] at this
    exact List.count_eq_zero.1 this ha
  have hcnt : ∀ r ∈ (patG k R).image (fun t => (1 : ℤ) :: t), ∀ b : ℤ,
      r.count b = if b = 0 then k else if b = 1 then k+1 else if b = 2 then k else 0 := by
    intro r hr b
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨h1, h2⟩ := (mem_patG k R hR0 r').1 hr'
    by_cases hb : b = 0
    · subst hb
      rw [List.count_cons_of_ne (by norm_num), h1, if_pos rfl]
    · have : r'.count b = R.count b := by
        rw [← h2, List.count_filter (by simpa using hb)]
      rw [List.count_cons, this, hT b]
      simp only [beq_iff_eq]
      split_ifs <;> omega
  have hiff : ∀ l : List ℤ, l.Perm L →
      ((List.range l.length).all (fun j => (l.take (j + 1)).sum % 3 != 0) = true ↔
        l.map (· % 3) ∈ (patG k R).image (fun t => (1 : ℤ) :: t)) := by
    intro l hl
    rw [hpat l (List.mem_permutations.2 hl), ← List.head?_map]
    have h0 : (l.map (· % 3)).count 0 = k := by
      rw [(hl.map _).count_eq, hres 0, if_pos rfl]
    generalize l.map (· % 3) = r at *
    constructor
    · rintro ⟨ha, hb⟩
      cases r with
      | nil => simp at hb
      | cons x r' =>
        have hx : x ≠ 0 := by
          rintro rfl
          exact ha rfl
        rw [List.filter_cons_of_pos (by simpa using hx), List.cons.injEq] at hb
        obtain ⟨rfl, hb⟩ := hb
        rw [List.count_cons_of_ne hx] at h0
        exact Finset.mem_image.2 ⟨r', (mem_patG k R hR0 r').2 ⟨h0, hb⟩, rfl⟩
    · intro h
      obtain ⟨r', hr', rfl⟩ := Finset.mem_image.1 h
      obtain ⟨h1, h2⟩ := (mem_patG k R hR0 r').1 hr'
      refine ⟨by simp, ?_⟩
      rw [List.filter_cons_of_pos (by simp), h2]
  have hset : (L.permutations.filter
      (fun l => (List.range l.length).all (fun j => (l.take (j + 1)).sum % 3 != 0))).toFinset
      = ((patG k R).image (fun t => (1 : ℤ) :: t)).biUnion (resF L.toFinset) := by
    ext l
    simp only [List.mem_toFinset, List.mem_filter, List.mem_permutations, Finset.mem_biUnion, mem_resF]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨_, (hiff l h1).1 h2, h1.nodup_iff.2 hnd, List.toFinset_eq_of_perm _ _ h1, rfl⟩
    · rintro ⟨r, hr, h1, h2, rfl⟩
      have hp : l.Perm L := (List.perm_ext_iff_of_nodup h1 hnd).2
        (fun a => by rw [← List.mem_toFinset, h2, List.mem_toFinset])
      exact ⟨hp, (hiff l hp).2 hr⟩
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_permutations L hnd).filter _), hset,
    Finset.card_biUnion]
  · have hfib : ∀ r ∈ (patG k R).image (fun t => (1 : ℤ) :: t),
        (resF L.toFinset r).card = k ! * ((k + 1)! * k !) := by
      intro r hr
      have hc := hcnt r hr
      rw [card_resF {0, 1, 2} r]
      · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
          hc 0, hc 1, hc 2]
        norm_num
      · intro b hb
        have h1 := List.count_pos_iff.2 hb
        rw [hc b] at h1
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hne
        push_neg at hne
        simp [hne.1, hne.2.1, hne.2.2] at h1
      · intro b
        rw [hc b, ← hres b]
        have e : L.toFinset.filter (fun x => x % 3 = b)
            = (L.filter (fun x => decide (x % 3 = b))).toFinset := by
          ext x
          simp
        rw [e, List.toFinset_card_of_nodup (hnd.filter _),
          List.count, List.countP_map, List.countP_eq_length_filter]
        exact congrArg List.length (List.filter_congr (fun x _ => by
          rw [Bool.eq_iff_iff]; simp))
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
      Finset.card_image_of_injective _ List.cons_injective, card_patG k R hR0, hlen,
      show k + 2 * k = 3 * k by ring, Nat.descFactorial_eq_factorial_mul_choose]
    ring
  · intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl hl'
    exact hxy (((mem_resF x _ l).1 hl).2.2.symm.trans ((mem_resF y _ l).1 hl').2.2)

lemma arith_identity (k : ℕ) :
    (((3 * k).descFactorial k * k ! * (k + 1)! : ℕ) : ℚ) =
      (((3 * k + 1)! : ℕ) : ℚ) * putnam_2007_a3_solution k := by
  have h : (2*k)! * (3*k).descFactorial k = (3*k)! := by
    have := Nat.factorial_mul_descFactorial (show k ≤ 3*k by omega)
    rwa [show 3*k - k = 2*k by omega] at this
  have h2 : ((2*k)! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h3 : (3*(k:ℚ)+1) ≠ 0 := by positivity
  simp only [putnam_2007_a3_solution]
  rw [Nat.factorial_succ (3*k), ← h, mul_div_assoc', eq_div_iff (mul_ne_zero h3 h2)]
  push_cast
  ring

theorem putnam_2007_a3
    (k : ℕ)
    (kpos : k > 0)
    (perms : Set (Fin (3 * k + 1) → ℤ))
    (goodperms : Set (Fin (3 * k + 1) → ℤ))
    (hgoodperms : goodperms = {f ∈ perms | ¬∃ j : Fin (3 * k + 1), 3 ∣ ∑ i : Fin (3 * k + 1), ite (i ≤ j) (f i) 0})
    (hperms : perms = {f : Fin (3 * k + 1) → ℤ | ∀ y ∈ Icc 1 (3 * k + 1), ∃! x : Fin (3 * k + 1), f x = y})
    : (goodperms.ncard = perms.ncard * (putnam_2007_a3_solution k)) := by
  rw [good_ncard_eq_list_count k perms goodperms hgoodperms hperms,
    perms_ncard_eq k perms hperms, list_count_eq k]
  exact arith_identity k

#print axioms putnam_2007_a3
