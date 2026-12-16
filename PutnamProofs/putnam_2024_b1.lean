import Mathlib

-- The answer below is PutnamBench's reference answer, given to the prover.
noncomputable abbrev putnam_2024_b1_solution : Set (ℕ × ℕ) := {(2*l+1, l+1) | (l : ℕ)}
/--
Let $n$ and $k$ be positive integers. The square in the $i$th row and
$j$th column of an $n$-by-$n$ grid contains the number $i + j - k$.
For which $n$ and $k$ is it possible to select $n$ squares from the
grid, no two in the same row or column, such that the numbers
contained in the selected squares are exactly $1, ..., n$?
-/
-- (The header's docstring attaches to the first declaration below.)
-- An injective self-map of `Fin n` permutes the values, so the sums agree.
lemma sum_val_perm (n : ℕ) (f : Fin n → Fin n) (hf : f.Injective) :
    ∑ i, ((f i : ℕ) : ℤ) = ∑ i : Fin n, ((i : ℕ) : ℤ) := by
  have hb : Function.Bijective f := Finite.injective_iff_bijective.mp hf
  exact Equiv.sum_comp (Equiv.ofBijective f hb) (fun i : Fin n => ((i : ℕ) : ℤ))
lemma two_mul_sum_fin (n : ℕ) :
    2 * ∑ i : Fin n, ((i : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    push_cast
    rw [mul_add, ih]
    ring
lemma two_mul_sum_of_range (n : ℕ) (g : Fin n → ℤ)
    (hg : Set.range g = Set.Icc 1 (n : ℤ)) :
    2 * ∑ i, g i = (n : ℤ) * ((n : ℤ) + 1) := by
  have himg : Finset.image g Finset.univ = Finset.Icc 1 (n:ℤ) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
    have := Set.ext_iff.mp hg x
    simpa [Set.mem_range, Set.mem_Icc] using this
  have hcard : (Finset.image g Finset.univ).card = (Finset.univ : Finset (Fin n)).card := by
    rw [himg]; simp
  have hinj : Function.Injective g := by
    intro a b h
    exact Finset.injOn_of_card_image_eq hcard (by simp) (by simp) h
  have hsum : ∑ i, g i = ∑ x ∈ Finset.Icc 1 (n:ℤ), x := by
    rw [← himg, Finset.sum_image (fun a _ b _ h => hinj h)]
  rw [hsum]
  have key : ∀ m : ℕ, 2 * ∑ x ∈ Finset.Icc 1 (m:ℤ), x = (m:ℤ) * ((m:ℤ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hs : Finset.Icc 1 (((m+1:ℕ):ℤ)) = insert ((m:ℤ)+1) (Finset.Icc 1 (m:ℤ)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        push_cast
        constructor <;> intro h <;> omega
      rw [hs, Finset.sum_insert (by simp), mul_add, ih]
      push_cast
      ring
  exact key n
lemma necessary (n k : ℕ) (hn : 0 < n) (G : Fin n → Fin n → ℤ)
    (hG : ∀ i j, G i j = ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ) + 2 - (k : ℤ))
    (f : Fin n → Fin n) (hf : f.Injective)
    (hr : Set.range (fun i => G i (f i)) = Set.Icc (1 : ℤ) n) :
    n + 1 = 2 * k := by
  have h1 := sum_val_perm n f hf
  have h2 := two_mul_sum_fin n
  have h3 : 2 * ∑ i, G i (f i) = (n : ℤ) * ((n : ℤ) + 1) :=
    two_mul_sum_of_range n (fun i => G i (f i)) hr
  have hsum : ∑ i, G i (f i) = ∑ i : Fin n, ((i : ℕ) : ℤ) + ∑ i, ((f i : ℕ) : ℤ) + 2 * (n : ℤ) - (n : ℤ) * (k : ℤ) := by
    simp only [hG, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum, h1] at h3
  have h4 : (n : ℤ) * ((n : ℤ) + 1 - 2 * (k : ℤ)) = 0 := by
    nlinarith [h2, h3]
  rcases mul_eq_zero.mp h4 with h | h
  · omega
  · omega
lemma construction (l : ℕ) (G : Fin (2*l+1) → Fin (2*l+1) → ℤ)
    (hG : ∀ i j, G i j = ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ) + 2 - ((l + 1 : ℕ) : ℤ)) :
    ∃ f : Fin (2*l+1) → Fin (2*l+1), f.Injective ∧
      Set.range (fun i => G i (f i)) = Set.Icc (1 : ℤ) ((2*l+1 : ℕ) : ℤ) := by
  refine ⟨fun i => ⟨if i.val ≤ l then i.val + l else i.val - l - 1,
    by have := i.isLt; split_ifs <;> omega⟩, ?_, ?_⟩
  · intro a b h
    have ha := a.isLt
    have hb := b.isLt
    simp only [Fin.mk.injEq] at h
    apply Fin.ext
    split_ifs at h <;> omega
  · ext v
    simp only [Set.mem_range, Set.mem_Icc]
    constructor
    · rintro ⟨i, hi⟩
      rw [hG] at hi
      have h2 := i.isLt
      by_cases h : i.val ≤ l
      · simp [h] at hi
        omega
      · simp [h] at hi
        omega
    · rintro ⟨h1, h2⟩
      lift v to ℕ using (by omega) with w
      by_cases hp : w % 2 = 1
      · have hle : (w-1)/2 ≤ l := by omega
        refine ⟨⟨(w-1)/2, by omega⟩, ?_⟩
        rw [hG]
        simp [hle] <;> omega
      · have hle : ¬ (l + w/2 ≤ l) := by omega
        refine ⟨⟨l + w/2, by omega⟩, ?_⟩
        rw [hG]
        simp [hle] <;> omega

theorem putnam_2024_b1
    (grid : (n : ℕ) → ℕ → Fin n → Fin n → ℤ)
    (grid_def : ∀ n k i j, grid n k i j = i.succ + j.succ - k)
    (valid : ℕ → ℕ → Prop)
    (valid_def : ∀ n k, valid n k ↔ 0 < n ∧ 0 < k ∧
      ∃ (f : Fin n → Fin n), f.Injective ∧
        Set.range (fun i => grid n k i (f i)) = Set.Icc (1 : ℤ) n) :
    { (n, k) | valid n k } = putnam_2024_b1_solution := by
  have hG : ∀ n k (i j : Fin n),
      grid n k i j = ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ) + 2 - (k : ℤ) := by
    intro n k i j
    rw [grid_def]
    push_cast [Fin.val_succ]
    ring
  ext ⟨n, k⟩
  constructor
  · intro h
    have h' : valid n k := h
    obtain ⟨hn, hk, f, hf, hr⟩ := (valid_def n k).1 h'
    have hnk := necessary n k hn (grid n k) (hG n k) f hf hr
    simp only [putnam_2024_b1_solution, Set.mem_setOf_eq]
    refine ⟨k - 1, ?_⟩
    rw [Prod.mk.injEq]
    constructor <;> omega
  · intro h
    simp only [putnam_2024_b1_solution, Set.mem_setOf_eq] at h
    obtain ⟨l, hl⟩ := h
    rw [Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    show valid _ _
    rw [valid_def]
    obtain ⟨f, hf, hr⟩ := construction l (grid (2*l+1) (l+1)) (hG _ _)
    exact ⟨by omega, by omega, f, hf, hr⟩

#print axioms putnam_2024_b1
