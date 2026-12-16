import Mathlib

-- The answer below is PutnamBench's reference answer, given to the prover.
noncomputable abbrev putnam_2024_b1_solution : Set (â„• Ã— â„•) := {(2*l+1, l+1) | (l : â„•)}
/--
Let $n$ and $k$ be positive integers. The square in the $i$th row and
$j$th column of an $n$-by-$n$ grid contains the number $i + j - k$.
For which $n$ and $k$ is it possible to select $n$ squares from the
grid, no two in the same row or column, such that the numbers
contained in the selected squares are exactly $1, ..., n$?
-/
-- (The header's docstring attaches to the first declaration below.)
-- An injective self-map of `Fin n` permutes the values, so the sums agree.
lemma sum_val_perm (n : â„•) (f : Fin n â†’ Fin n) (hf : f.Injective) :
    âˆ‘ i, ((f i : â„•) : â„¤) = âˆ‘ i : Fin n, ((i : â„•) : â„¤) := by
  have hb : Function.Bijective f := Finite.injective_iff_bijective.mp hf
  exact Equiv.sum_comp (Equiv.ofBijective f hb) (fun i : Fin n => ((i : â„•) : â„¤))
lemma two_mul_sum_fin (n : â„•) :
    2 * âˆ‘ i : Fin n, ((i : â„•) : â„¤) = (n : â„¤) * ((n : â„¤) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    push_cast
    rw [mul_add, ih]
    ring
lemma two_mul_sum_of_range (n : â„•) (g : Fin n â†’ â„¤)
    (hg : Set.range g = Set.Icc 1 (n : â„¤)) :
    2 * âˆ‘ i, g i = (n : â„¤) * ((n : â„¤) + 1) := by
  have himg : Finset.image g Finset.univ = Finset.Icc 1 (n:â„¤) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
    have := Set.ext_iff.mp hg x
    simpa [Set.mem_range, Set.mem_Icc] using this
  have hcard : (Finset.image g Finset.univ).card = (Finset.univ : Finset (Fin n)).card := by
    rw [himg]; simp
  have hinj : Function.Injective g := by
    intro a b h
    exact Finset.injOn_of_card_image_eq hcard (by simp) (by simp) h
  have hsum : âˆ‘ i, g i = âˆ‘ x âˆˆ Finset.Icc 1 (n:â„¤), x := by
    rw [â† himg, Finset.sum_image (fun a _ b _ h => hinj h)]
  rw [hsum]
  have key : âˆ€ m : â„•, 2 * âˆ‘ x âˆˆ Finset.Icc 1 (m:â„¤), x = (m:â„¤) * ((m:â„¤) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hs : Finset.Icc 1 (((m+1:â„•):â„¤)) = insert ((m:â„¤)+1) (Finset.Icc 1 (m:â„¤)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        push_cast
        constructor <;> intro h <;> omega
      rw [hs, Finset.sum_insert (by simp), mul_add, ih]
      push_cast
      ring
  exact key n
lemma necessary (n k : â„•) (hn : 0 < n) (G : Fin n â†’ Fin n â†’ â„¤)
    (hG : âˆ€ i j, G i j = ((i : â„•) : â„¤) + ((j : â„•) : â„¤) + 2 - (k : â„¤))
    (f : Fin n â†’ Fin n) (hf : f.Injective)
    (hr : Set.range (fun i => G i (f i)) = Set.Icc (1 : â„¤) n) :
    n + 1 = 2 * k := by
  have h1 := sum_val_perm n f hf
  have h2 := two_mul_sum_fin n
  have h3 : 2 * âˆ‘ i, G i (f i) = (n : â„¤) * ((n : â„¤) + 1) :=
    two_mul_sum_of_range n (fun i => G i (f i)) hr
  have hsum : âˆ‘ i, G i (f i) = âˆ‘ i : Fin n, ((i : â„•) : â„¤) + âˆ‘ i, ((f i : â„•) : â„¤) + 2 * (n : â„¤) - (n : â„¤) * (k : â„¤) := by
    simp only [hG, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum, h1] at h3
  have h4 : (n : â„¤) * ((n : â„¤) + 1 - 2 * (k : â„¤)) = 0 := by
    nlinarith [h2, h3]
  rcases mul_eq_zero.mp h4 with h | h
  Â· omega
  Â· omega
lemma construction (l : â„•) (G : Fin (2*l+1) â†’ Fin (2*l+1) â†’ â„¤)
    (hG : âˆ€ i j, G i j = ((i : â„•) : â„¤) + ((j : â„•) : â„¤) + 2 - ((l + 1 : â„•) : â„¤)) :
    âˆƒ f : Fin (2*l+1) â†’ Fin (2*l+1), f.Injective âˆ§
      Set.range (fun i => G i (f i)) = Set.Icc (1 : â„¤) ((2*l+1 : â„•) : â„¤) := by
  refine âŸ¨fun i => âŸ¨if i.val â‰¤ l then i.val + l else i.val - l - 1,
    by have := i.isLt; split_ifs <;> omegaâŸ©, ?_, ?_âŸ©
  Â· intro a b h
    have ha := a.isLt
    have hb := b.isLt
    simp only [Fin.mk.injEq] at h
    apply Fin.ext
    split_ifs at h <;> omega
  Â· ext v
    simp only [Set.mem_range, Set.mem_Icc]
    constructor
    Â· rintro âŸ¨i, hiâŸ©
      rw [hG] at hi
      have h2 := i.isLt
      by_cases h : i.val â‰¤ l
      Â· simp [h] at hi
        omega
      Â· simp [h] at hi
        omega
    Â· rintro âŸ¨h1, h2âŸ©
      lift v to â„• using (by omega) with w
      by_cases hp : w % 2 = 1
      Â· have hle : (w-1)/2 â‰¤ l := by omega
        refine âŸ¨âŸ¨(w-1)/2, by omegaâŸ©, ?_âŸ©
        rw [hG]
        simp [hle] <;> omega
      Â· have hle : Â¬ (l + w/2 â‰¤ l) := by omega
        refine âŸ¨âŸ¨l + w/2, by omegaâŸ©, ?_âŸ©
        rw [hG]
        simp [hle] <;> omega

theorem putnam_2024_b1
    (grid : (n : â„•) â†’ â„• â†’ Fin n â†’ Fin n â†’ â„¤)
    (grid_def : âˆ€ n k i j, grid n k i j = i.succ + j.succ - k)
    (valid : â„• â†’ â„• â†’ Prop)
    (valid_def : âˆ€ n k, valid n k â†” 0 < n âˆ§ 0 < k âˆ§
      âˆƒ (f : Fin n â†’ Fin n), f.Injective âˆ§
        Set.range (fun i => grid n k i (f i)) = Set.Icc (1 : â„¤) n) :
    { (n, k) | valid n k } = putnam_2024_b1_solution := by
  have hG : âˆ€ n k (i j : Fin n),
      grid n k i j = ((i : â„•) : â„¤) + ((j : â„•) : â„¤) + 2 - (k : â„¤) := by
    intro n k i j
    rw [grid_def]
    push_cast [Fin.val_succ]
    ring
  ext âŸ¨n, kâŸ©
  constructor
  Â· intro h
    have h' : valid n k := h
    obtain âŸ¨hn, hk, f, hf, hrâŸ© := (valid_def n k).1 h'
    have hnk := necessary n k hn (grid n k) (hG n k) f hf hr
    simp only [putnam_2024_b1_solution, Set.mem_setOf_eq]
    refine âŸ¨k - 1, ?_âŸ©
    rw [Prod.mk.injEq]
    constructor <;> omega
  Â· intro h
    simp only [putnam_2024_b1_solution, Set.mem_setOf_eq] at h
    obtain âŸ¨l, hlâŸ© := h
    rw [Prod.mk.injEq] at hl
    obtain âŸ¨rfl, rflâŸ© := hl
    show valid _ _
    rw [valid_def]
    obtain âŸ¨f, hf, hrâŸ© := construction l (grid (2*l+1) (l+1)) (hG _ _)
    exact âŸ¨by omega, by omega, f, hf, hrâŸ©

#print axioms putnam_2024_b1
