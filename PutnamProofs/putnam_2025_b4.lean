import Mathlib

open BigOperators Finset Matrix

/--
For $n \geq 2$, let $A = [a_{i,j}]_{i,j=1}^n$ be an $n$-by-$n$ matrix of nonnegative integers such that:
(a) $a_{i,j} = 0$ when $i + j \leq n$;
(b) $a_{i+1,j} \in \{a_{i,j}, a_{i,j} + 1\}$ when $1 \leq i \leq n-1$ and $1 \leq j \leq n$; and
(c) $a_{i,j+1} \in \{a_{i,j}, a_{i,j} + 1\}$ when $1 \leq i \leq n$ and $1 \leq j \leq n-1$.

Let $S$ be the sum of the entries of $A$, and let $N$ be the number of nonzero entries of $A$.
Prove that $S \leq \frac{(n+2)N}{3}$.
-/
lemma aux_ivt (h : â„• â†’ â„•) : âˆ€ m, h 0 â‰¤ 1 â†’ 2 â‰¤ h m â†’
    (âˆ€ j, j < m â†’ h (j+1) â‰¤ h j + 1) â†’ âˆƒ j < m, h j = 1 := by
  intro m
  induction m with
  | zero => intro a b _; omega
  | succ m ih =>
    intro a b c
    by_cases hm : 2 â‰¤ h m
    Â· obtain âŸ¨j, hj, eâŸ© := ih a hm (fun j hj => c j (by omega))
      exact âŸ¨j, by omega, eâŸ©
    Â· have := c m (by omega)
      exact âŸ¨m, by omega, by omegaâŸ©

lemma aux_arith (A B k e m : â„•) (h1 : 2*A â‰¤ (m-1)*B) (h2 : k â‰¤ B) (h3 : k â‰¤ m)
    (hm : 1 â‰¤ m) (he : 1 â‰¤ e) : 2*(A+k) â‰¤ m*(B+e) := by
  obtain âŸ¨t, rflâŸ© : âˆƒ t, m = t+1 := âŸ¨m-1, by omegaâŸ©
  rw [Nat.add_sub_cancel] at h1
  have : t+1 â‰¤ (t+1)*e := Nat.le_mul_of_pos_right _ he
  have hexp : (t+1)*(B+e) = t*B + B + (t+1)*e := by ring
  rw [hexp]
  generalize (t+1)*e = P at *
  generalize t*B = Q at *
  omega

lemma aux_main : âˆ€ (n : â„•) (f : â„• â†’ â„• â†’ â„•),
    (âˆ€ i j, i < n â†’ j < n â†’ f i j â‰¤ i + j + 2 - n) â†’
    (âˆ€ i j, i + 1 < n â†’ j < n â†’ f (i + 1) j = f i j âˆ¨ f (i + 1) j = f i j + 1) â†’
    (âˆ€ i j, i < n â†’ j + 1 < n â†’ f i (j + 1) = f i j âˆ¨ f i (j + 1) = f i j + 1) â†’
    2 * (âˆ‘ i âˆˆ range n, âˆ‘ j âˆˆ range n, (if 2 â‰¤ f i j then 1 else 0 : â„•))
      â‰¤ (n - 1) * (âˆ‘ i âˆˆ range n, âˆ‘ j âˆˆ range n, (if f i j = 1 then 1 else 0 : â„•)) := by
  intro n
  induction n with
  | zero => intros; simp
  | succ m ih =>
    intro f hbd hr hc
    have IH := ih (fun i j => f (i+1) j)
      (by
        intro i j hi hj
        have := hbd (i+1) j (by omega) (by omega)
        show f (i+1) j â‰¤ i + j + 2 - m
        omega)
      (by intro i j hi hj; exact hr (i+1) j (by omega) (by omega))
      (by intro i j hi hj; exact hc (i+1) j (by omega) (by omega))
    beta_reduce at IH
    have split : âˆ€ (P : â„• â†’ â„•), âˆ‘ i âˆˆ range (m+1), âˆ‘ j âˆˆ range (m+1), P (f i j)
        = (âˆ‘ i âˆˆ range m, âˆ‘ j âˆˆ range m, P (f (i+1) j)) + (âˆ‘ i âˆˆ range m, P (f (i+1) m))
          + âˆ‘ j âˆˆ range (m+1), P (f 0 j) := by
      intro P
      rw [Finset.sum_range_succ', â† Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_range_succ _ _)
    have s2 := split (fun x => if 2 â‰¤ x then 1 else 0)
    have s1 := split (fun x => if x = 1 then 1 else 0)
    beta_reduce at s2 s1
    have z : âˆ‘ j âˆˆ range (m+1), (if 2 â‰¤ f 0 j then 1 else 0 : â„•) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [mem_range] at hj
      have := hbd 0 j (by omega) hj
      rw [if_neg (by omega)]
    rw [s2, s1, z, Nat.add_sub_cancel]
    set A := âˆ‘ i âˆˆ range m, âˆ‘ j âˆˆ range m, (if 2 â‰¤ f (i+1) j then 1 else 0 : â„•)
    set B := âˆ‘ i âˆˆ range m, âˆ‘ j âˆˆ range m, (if f (i+1) j = 1 then 1 else 0 : â„•)
    set k := âˆ‘ i âˆˆ range m, (if 2 â‰¤ f (i+1) m then 1 else 0 : â„•) with hk
    set e1 := âˆ‘ i âˆˆ range m, (if f (i+1) m = 1 then 1 else 0 : â„•) with he1
    set e2 := âˆ‘ j âˆˆ range (m+1), (if f 0 j = 1 then 1 else 0 : â„•) with he2
    have hkB : k â‰¤ B := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mem_range] at hi
      split_ifs with h
      Â· obtain âŸ¨j, hj, eâŸ© := aux_ivt (f (i+1)) m
          (by have := hbd (i+1) 0 (by omega) (by omega); omega) h
          (fun j hj => by rcases hc (i+1) j (by omega) (by omega) with h' | h' <;> omega)
        calc 1 = (if f (i+1) j = 1 then 1 else 0 : â„•) := by rw [if_pos e]
          _ â‰¤ _ := Finset.single_le_sum (f := fun j => (if f (i+1) j = 1 then 1 else 0 : â„•))
              (fun _ _ => Nat.zero_le _) (mem_range.2 hj)
      Â· exact Nat.zero_le _
    have hkm : k â‰¤ m := by
      calc k â‰¤ âˆ‘ i âˆˆ range m, 1 := Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
        _ = m := by simp
    show 2 * (A + k) â‰¤ m * (B + e1 + e2)
    by_cases hk0 : k = 0
    Â· rw [hk0, add_zero]
      exact le_trans IH (Nat.mul_le_mul (Nat.sub_le _ _) (by omega))
    Â· have he : 1 â‰¤ e1 + e2 := by
        obtain âŸ¨i, hi, hi2âŸ© := Finset.exists_ne_zero_of_sum_ne_zero hk0
        have h2 : 2 â‰¤ f (i+1) m := by
          by_contra hh
          exact hi2 (if_neg hh)
        rw [mem_range] at hi
        obtain âŸ¨x, hx, exâŸ© := aux_ivt (fun x => f x m) (i+1)
          (by have := hbd 0 m (by omega) (by omega); show f 0 m â‰¤ 1; omega) h2
          (fun j hj => by
            show f (j+1) m â‰¤ f j m + 1
            rcases hr j m (by omega) (by omega) with h' | h' <;> omega)
        beta_reduce at ex
        cases x with
        | zero =>
          have : (if f 0 m = 1 then 1 else 0 : â„•) â‰¤ e2 :=
            Finset.single_le_sum (f := fun j => (if f 0 j = 1 then 1 else 0 : â„•))
              (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
          rw [if_pos ex] at this
          omega
        | succ y =>
          have : (if f (y+1) m = 1 then 1 else 0 : â„•) â‰¤ e1 :=
            Finset.single_le_sum (f := fun i => (if f (i+1) m = 1 then 1 else 0 : â„•))
              (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
          rw [if_pos ex] at this
          omega
      have hm1 : 1 â‰¤ m := by omega
      rw [add_assoc B]
      exact aux_arith A B k (e1 + e2) m IH hkB hkm hm1 he

lemma key_count (n : â„•) (f : â„• â†’ â„• â†’ â„•)
    (hbd : âˆ€ i j, i < n â†’ j < n â†’ f i j â‰¤ i + j + 2 - n)
    (hr : âˆ€ i j, i + 1 < n â†’ j < n â†’ f (i + 1) j = f i j âˆ¨ f (i + 1) j = f i j + 1)
    (hc : âˆ€ i j, i < n â†’ j + 1 < n â†’ f i (j + 1) = f i j âˆ¨ f i (j + 1) = f i j + 1) :
    (n + 1) * ((range n Ã—Ë¢ range n).filter (fun p => 2 â‰¤ f p.1 p.2)).card
      â‰¤ (n - 1) * ((range n Ã—Ë¢ range n).filter (fun p => f p.1 p.2 â‰  0)).card := by
  have h := aux_main n f hbd hr hc
  have e2 : ((range n Ã—Ë¢ range n).filter (fun p => 2 â‰¤ f p.1 p.2)).card
      = âˆ‘ i âˆˆ range n, âˆ‘ j âˆˆ range n, (if 2 â‰¤ f i j then 1 else 0 : â„•) := by
    rw [Finset.card_filter, Finset.sum_product]
  have e1 : ((range n Ã—Ë¢ range n).filter (fun p => f p.1 p.2 â‰  0)).card
      = (âˆ‘ i âˆˆ range n, âˆ‘ j âˆˆ range n, (if f i j = 1 then 1 else 0 : â„•))
        + âˆ‘ i âˆˆ range n, âˆ‘ j âˆˆ range n, (if 2 â‰¤ f i j then 1 else 0 : â„•) := by
    rw [Finset.card_filter, Finset.sum_product, â† Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [â† Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    show (if f i j â‰  0 then 1 else 0 : â„•)
      = (if f i j = 1 then 1 else 0 : â„•) + (if 2 â‰¤ f i j then 1 else 0 : â„•)
    split_ifs <;> omega
  have fin : âˆ€ X Y : â„•, 2 * X â‰¤ (n - 1) * Y â†’ (n + 1) * X â‰¤ (n - 1) * (Y + X) := by
    intro X Y hXY
    rcases Nat.eq_zero_or_pos n with h0 | hn
    Â· subst h0
      simp at hXY âŠ¢
      omega
    Â· have : n + 1 = (n - 1) + 2 := by omega
      rw [this, add_mul, mul_add]
      omega
  rw [e1, e2]
  exact fin _ _ h

lemma shift_good (n : â„•) (f : â„• â†’ â„• â†’ â„•)
    (hbd : âˆ€ i j, i < n + 1 â†’ j < n + 1 â†’ f i j â‰¤ i + j + 2 - (n + 1))
    (hr : âˆ€ i j, i + 1 < n + 1 â†’ j < n + 1 â†’
      f (i + 1) j = f i j âˆ¨ f (i + 1) j = f i j + 1)
    (hc : âˆ€ i j, i < n + 1 â†’ j + 1 < n + 1 â†’
      f i (j + 1) = f i j âˆ¨ f i (j + 1) = f i j + 1) :
    (âˆ€ i j, i < n â†’ j < n â†’ f (i + 1) (j + 1) - 1 â‰¤ i + j + 2 - n) âˆ§
    (âˆ€ i j, i + 1 < n â†’ j < n â†’
      f (i + 1 + 1) (j + 1) - 1 = f (i + 1) (j + 1) - 1 âˆ¨
      f (i + 1 + 1) (j + 1) - 1 = f (i + 1) (j + 1) - 1 + 1) âˆ§
    (âˆ€ i j, i < n â†’ j + 1 < n â†’
      f (i + 1) (j + 1 + 1) - 1 = f (i + 1) (j + 1) - 1 âˆ¨
      f (i + 1) (j + 1 + 1) - 1 = f (i + 1) (j + 1) - 1 + 1) := by
  refine âŸ¨?_, ?_, ?_âŸ©
  Â· intro i j hi hj
    have h := hbd (i + 1) (j + 1) (by omega) (by omega)
    omega
  Â· intro i j hi hj
    have h := hr (i + 1) (j + 1) (by omega) (by omega)
    omega
  Â· intro i j hi hj
    have h := hc (i + 1) (j + 1) (by omega) (by omega)
    omega

lemma sum_shift (n : â„•) (f : â„• â†’ â„• â†’ â„•)
    (hbd : âˆ€ i j, i < n + 1 â†’ j < n + 1 â†’ f i j â‰¤ i + j + 2 - (n + 1)) :
    âˆ‘ p âˆˆ range (n + 1) Ã—Ë¢ range (n + 1), f p.1 p.2
      = ((range (n + 1) Ã—Ë¢ range (n + 1)).filter (fun p => f p.1 p.2 â‰  0)).card
        + âˆ‘ p âˆˆ range n Ã—Ë¢ range n, (f (p.1 + 1) (p.2 + 1) - 1) := by
  have h1 : âˆ‘ p âˆˆ range (n + 1) Ã—Ë¢ range (n + 1), f p.1 p.2
      = âˆ‘ p âˆˆ range (n + 1) Ã—Ë¢ range (n + 1),
        ((if f p.1 p.2 â‰  0 then 1 else 0) + (f p.1 p.2 - 1)) :=
    sum_congr rfl (fun p _ => by split_ifs <;> omega)
  rw [h1, sum_add_distrib, â† card_filter]
  congr 1
  rw [sum_product, sum_product]
  dsimp only
  rw [sum_range_succ']
  have h0 : âˆ‘ j âˆˆ range (n + 1), (f 0 j - 1) = 0 :=
    sum_eq_zero (fun j hj => by
      have := mem_range.1 hj
      have := hbd 0 j (by omega) (mem_range.1 hj)
      omega)
  rw [h0, add_zero]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.1 hi
  rw [sum_range_succ']
  have h2 : f (i + 1) 0 - 1 = 0 := by
    have := hbd (i + 1) 0 (by omega) (by omega)
    omega
  rw [h2, add_zero]

lemma card_shift (n : â„•) (f : â„• â†’ â„• â†’ â„•)
    (hbd : âˆ€ i j, i < n + 1 â†’ j < n + 1 â†’ f i j â‰¤ i + j + 2 - (n + 1)) :
    ((range n Ã—Ë¢ range n).filter (fun p => f (p.1 + 1) (p.2 + 1) - 1 â‰  0)).card
      = ((range (n + 1) Ã—Ë¢ range (n + 1)).filter (fun p => 2 â‰¤ f p.1 p.2)).card := by
  apply Finset.card_bij (fun p _ => (p.1 + 1, p.2 + 1))
  Â· intro p hp
    simp only [mem_filter, mem_product, mem_range] at hp âŠ¢
    refine âŸ¨âŸ¨by omega, by omegaâŸ©, by omegaâŸ©
  Â· intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  Â· intro b hb
    simp only [mem_filter, mem_product, mem_range] at hb
    obtain âŸ¨âŸ¨h1, h2âŸ©, h3âŸ© := hb
    have := hbd b.1 b.2 h1 h2
    have e1 : b.1 - 1 + 1 = b.1 := by omega
    have e2 : b.2 - 1 + 1 = b.2 := by omega
    refine âŸ¨(b.1 - 1, b.2 - 1), ?_, Prod.ext e1 e2âŸ©
    simp only [mem_filter, mem_product, mem_range, e1, e2]
    refine âŸ¨âŸ¨by omega, by omegaâŸ©, by omegaâŸ©

lemma matrix_good (m : â„•) (A : Matrix (Fin (m + 2)) (Fin (m + 2)) â„•)
    (ha : âˆ€ (i j : Fin (m + 2)), (i : â„•) + (j : â„•) â‰¤ m â†’ A i j = 0)
    (hb : âˆ€ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j âˆ¨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : âˆ€ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) âˆ¨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (f : â„• â†’ â„• â†’ â„•)
    (hf : âˆ€ i j (hi : i < m + 2) (hj : j < m + 2), f i j = A âŸ¨i, hiâŸ© âŸ¨j, hjâŸ©) :
    (âˆ€ i j, i < m + 2 â†’ j < m + 2 â†’ f i j â‰¤ i + j + 2 - (m + 2)) âˆ§
    (âˆ€ i j, i + 1 < m + 2 â†’ j < m + 2 â†’
      f (i + 1) j = f i j âˆ¨ f (i + 1) j = f i j + 1) âˆ§
    (âˆ€ i j, i < m + 2 â†’ j + 1 < m + 2 â†’
      f i (j + 1) = f i j âˆ¨ f i (j + 1) = f i j + 1) := by
  have hR : âˆ€ i j, i + 1 < m + 2 â†’ j < m + 2 â†’
      f (i + 1) j = f i j âˆ¨ f (i + 1) j = f i j + 1 := by
    intro i j hi hj
    rw [hf (i + 1) j hi hj, hf i j (by omega) hj]
    exact hb âŸ¨i, by omegaâŸ© âŸ¨j, hjâŸ©
  have hC : âˆ€ i j, i < m + 2 â†’ j + 1 < m + 2 â†’
      f i (j + 1) = f i j âˆ¨ f i (j + 1) = f i j + 1 := by
    intro i j hi hj
    rw [hf i (j + 1) hi hj, hf i j hi (by omega)]
    exact hc âŸ¨i, hiâŸ© âŸ¨j, by omegaâŸ©
  refine âŸ¨?_, hR, hCâŸ©
  have key : âˆ€ s i j, i + j = s â†’ i < m + 2 â†’ j < m + 2 â†’
      f i j â‰¤ i + j + 2 - (m + 2) := by
    intro s
    induction s with
    | zero =>
      intro i j h hi hj
      have h0 : f i j = 0 := by
        rw [hf i j hi hj]
        exact ha âŸ¨i, hiâŸ© âŸ¨j, hjâŸ© (show i + j â‰¤ m by omega)
      omega
    | succ s ih =>
      intro i j h hi hj
      by_cases hle : i + j â‰¤ m
      Â· have h0 : f i j = 0 := by
          rw [hf i j hi hj]
          exact ha âŸ¨i, hiâŸ© âŸ¨j, hjâŸ© hle
        omega
      Â· rcases Nat.eq_zero_or_pos i with h0 | h0
        Â· obtain âŸ¨k, rflâŸ© : âˆƒ k, j = k + 1 := âŸ¨j - 1, by omegaâŸ©
          have h1 := hC i k hi hj
          have h2 := ih i k (by omega) hi (by omega)
          omega
        Â· obtain âŸ¨k, rflâŸ© : âˆƒ k, i = k + 1 := âŸ¨i - 1, by omegaâŸ©
          have h1 := hR k j hi hj
          have h2 := ih k j (by omega) (by omega) hj
          omega
  intro i j hi hj
  exact key _ i j rfl hi hj

lemma matrix_sum_card (m : â„•) (A : Matrix (Fin (m + 2)) (Fin (m + 2)) â„•)
    (f : â„• â†’ â„• â†’ â„•)
    (hf : âˆ€ i j (hi : i < m + 2) (hj : j < m + 2), f i j = A âŸ¨i, hiâŸ© âŸ¨j, hjâŸ©) :
    (âˆ‘ i : Fin (m + 2), âˆ‘ j : Fin (m + 2), A i j
      = âˆ‘ p âˆˆ range (m + 2) Ã—Ë¢ range (m + 2), f p.1 p.2) âˆ§
    (#{p : Fin (m + 2) Ã— Fin (m + 2) | A p.1 p.2 â‰  0}
      = ((range (m + 2) Ã—Ë¢ range (m + 2)).filter (fun p => f p.1 p.2 â‰  0)).card) := by
  constructor
  Â· rw [Finset.sum_product,
      â† Fin.sum_univ_eq_sum_range (fun i => âˆ‘ j âˆˆ range (m + 2), f i j)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [â† Fin.sum_univ_eq_sum_range (fun j => f i j)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact (hf i j i.2 j.2).symm
  Â· refine Finset.card_nbij (fun p => ((p.1 : â„•), (p.2 : â„•))) ?_ ?_ ?_
    Â· intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, mem_product,
        mem_range] at hp âŠ¢
      refine âŸ¨âŸ¨p.1.2, p.2.2âŸ©, ?_âŸ©
      rw [hf _ _ p.1.2 p.2.2]
      exact hp
    Â· intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    Â· intro q hq
      simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq] at hq
      obtain âŸ¨âŸ¨h1, h2âŸ©, h3âŸ© := hq
      refine âŸ¨(âŸ¨q.1, h1âŸ©, âŸ¨q.2, h2âŸ©), ?_, rflâŸ©
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      rw [â† hf _ _ h1 h2]
      exact h3

theorem putnam_2025_b4
    (m : â„•)
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) â„•)
    (ha : âˆ€ (i j : Fin (m + 2)), (i : â„•) + (j : â„•) â‰¤ m â†’ A i j = 0)
    (hb : âˆ€ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j âˆ¨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : âˆ€ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) âˆ¨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (S : â„•)
    (hS : S = âˆ‘ i : Fin (m + 2), âˆ‘ j : Fin (m + 2), A i j)
    (N : â„•)
    (hN : N = #{p : Fin (m + 2) Ã— Fin (m + 2) | A p.1 p.2 â‰  0}) :
    3 * S â‰¤ (m + 4) * N := by
  have main : âˆ€ (n : â„•) (f : â„• â†’ â„• â†’ â„•),
      (âˆ€ i j, i < n â†’ j < n â†’ f i j â‰¤ i + j + 2 - n) â†’
      (âˆ€ i j, i + 1 < n â†’ j < n â†’ f (i + 1) j = f i j âˆ¨ f (i + 1) j = f i j + 1) â†’
      (âˆ€ i j, i < n â†’ j + 1 < n â†’ f i (j + 1) = f i j âˆ¨ f i (j + 1) = f i j + 1) â†’
      3 * âˆ‘ p âˆˆ range n Ã—Ë¢ range n, f p.1 p.2
        â‰¤ (n + 2) * ((range n Ã—Ë¢ range n).filter (fun p => f p.1 p.2 â‰  0)).card := by
    intro n
    induction n with
    | zero => intro f _ _ _; simp
    | succ n ih =>
      intro f hbd hr hc
      obtain âŸ¨g1, g2, g3âŸ© := shift_good n f hbd hr hc
      have h1 : 3 * âˆ‘ p âˆˆ range n Ã—Ë¢ range n, (f (p.1 + 1) (p.2 + 1) - 1)
          â‰¤ (n + 2) * ((range n Ã—Ë¢ range n).filter
              (fun p => f (p.1 + 1) (p.2 + 1) - 1 â‰  0)).card :=
        ih (fun i j => f (i + 1) (j + 1) - 1) g1 g2 g3
      have h2 := key_count (n + 1) f hbd hr hc
      rw [card_shift n f hbd] at h1
      rw [sum_shift n f hbd]
      simp only [Nat.add_sub_cancel] at h2
      nlinarith [h1, h2]
  obtain âŸ¨f, hfâŸ© : âˆƒ f : â„• â†’ â„• â†’ â„•,
      âˆ€ i j (hi : i < m + 2) (hj : j < m + 2), f i j = A âŸ¨i, hiâŸ© âŸ¨j, hjâŸ© :=
    âŸ¨fun i j => if h : i < m + 2 âˆ§ j < m + 2 then A âŸ¨i, h.1âŸ© âŸ¨j, h.2âŸ© else 0,
      fun i j hi hj => by simp [hi, hj]âŸ©
  obtain âŸ¨h1, h2, h3âŸ© := matrix_good m A ha hb hc f hf
  have key := main (m + 2) f h1 h2 h3
  obtain âŸ¨hsum, hcardâŸ© := matrix_sum_card m A f hf
  rw [hS, hN, hsum, hcard]
  have e : m + 2 + 2 = m + 4 := by omega
  rw [e] at key
  exact key

#print axioms putnam_2025_b4
