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
lemma aux_ivt (h : ℕ → ℕ) : ∀ m, h 0 ≤ 1 → 2 ≤ h m →
    (∀ j, j < m → h (j+1) ≤ h j + 1) → ∃ j < m, h j = 1 := by
  intro m
  induction m with
  | zero => intro a b _; omega
  | succ m ih =>
    intro a b c
    by_cases hm : 2 ≤ h m
    · obtain ⟨j, hj, e⟩ := ih a hm (fun j hj => c j (by omega))
      exact ⟨j, by omega, e⟩
    · have := c m (by omega)
      exact ⟨m, by omega, by omega⟩

lemma aux_arith (A B k e m : ℕ) (h1 : 2*A ≤ (m-1)*B) (h2 : k ≤ B) (h3 : k ≤ m)
    (hm : 1 ≤ m) (he : 1 ≤ e) : 2*(A+k) ≤ m*(B+e) := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t+1 := ⟨m-1, by omega⟩
  rw [Nat.add_sub_cancel] at h1
  have : t+1 ≤ (t+1)*e := Nat.le_mul_of_pos_right _ he
  have hexp : (t+1)*(B+e) = t*B + B + (t+1)*e := by ring
  rw [hexp]
  generalize (t+1)*e = P at *
  generalize t*B = Q at *
  omega

lemma aux_main : ∀ (n : ℕ) (f : ℕ → ℕ → ℕ),
    (∀ i j, i < n → j < n → f i j ≤ i + j + 2 - n) →
    (∀ i j, i + 1 < n → j < n → f (i + 1) j = f i j ∨ f (i + 1) j = f i j + 1) →
    (∀ i j, i < n → j + 1 < n → f i (j + 1) = f i j ∨ f i (j + 1) = f i j + 1) →
    2 * (∑ i ∈ range n, ∑ j ∈ range n, (if 2 ≤ f i j then 1 else 0 : ℕ))
      ≤ (n - 1) * (∑ i ∈ range n, ∑ j ∈ range n, (if f i j = 1 then 1 else 0 : ℕ)) := by
  intro n
  induction n with
  | zero => intros; simp
  | succ m ih =>
    intro f hbd hr hc
    have IH := ih (fun i j => f (i+1) j)
      (by
        intro i j hi hj
        have := hbd (i+1) j (by omega) (by omega)
        show f (i+1) j ≤ i + j + 2 - m
        omega)
      (by intro i j hi hj; exact hr (i+1) j (by omega) (by omega))
      (by intro i j hi hj; exact hc (i+1) j (by omega) (by omega))
    beta_reduce at IH
    have split : ∀ (P : ℕ → ℕ), ∑ i ∈ range (m+1), ∑ j ∈ range (m+1), P (f i j)
        = (∑ i ∈ range m, ∑ j ∈ range m, P (f (i+1) j)) + (∑ i ∈ range m, P (f (i+1) m))
          + ∑ j ∈ range (m+1), P (f 0 j) := by
      intro P
      rw [Finset.sum_range_succ', ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_range_succ _ _)
    have s2 := split (fun x => if 2 ≤ x then 1 else 0)
    have s1 := split (fun x => if x = 1 then 1 else 0)
    beta_reduce at s2 s1
    have z : ∑ j ∈ range (m+1), (if 2 ≤ f 0 j then 1 else 0 : ℕ) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [mem_range] at hj
      have := hbd 0 j (by omega) hj
      rw [if_neg (by omega)]
    rw [s2, s1, z, Nat.add_sub_cancel]
    set A := ∑ i ∈ range m, ∑ j ∈ range m, (if 2 ≤ f (i+1) j then 1 else 0 : ℕ)
    set B := ∑ i ∈ range m, ∑ j ∈ range m, (if f (i+1) j = 1 then 1 else 0 : ℕ)
    set k := ∑ i ∈ range m, (if 2 ≤ f (i+1) m then 1 else 0 : ℕ) with hk
    set e1 := ∑ i ∈ range m, (if f (i+1) m = 1 then 1 else 0 : ℕ) with he1
    set e2 := ∑ j ∈ range (m+1), (if f 0 j = 1 then 1 else 0 : ℕ) with he2
    have hkB : k ≤ B := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mem_range] at hi
      split_ifs with h
      · obtain ⟨j, hj, e⟩ := aux_ivt (f (i+1)) m
          (by have := hbd (i+1) 0 (by omega) (by omega); omega) h
          (fun j hj => by rcases hc (i+1) j (by omega) (by omega) with h' | h' <;> omega)
        calc 1 = (if f (i+1) j = 1 then 1 else 0 : ℕ) := by rw [if_pos e]
          _ ≤ _ := Finset.single_le_sum (f := fun j => (if f (i+1) j = 1 then 1 else 0 : ℕ))
              (fun _ _ => Nat.zero_le _) (mem_range.2 hj)
      · exact Nat.zero_le _
    have hkm : k ≤ m := by
      calc k ≤ ∑ i ∈ range m, 1 := Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
        _ = m := by simp
    show 2 * (A + k) ≤ m * (B + e1 + e2)
    by_cases hk0 : k = 0
    · rw [hk0, add_zero]
      exact le_trans IH (Nat.mul_le_mul (Nat.sub_le _ _) (by omega))
    · have he : 1 ≤ e1 + e2 := by
        obtain ⟨i, hi, hi2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk0
        have h2 : 2 ≤ f (i+1) m := by
          by_contra hh
          exact hi2 (if_neg hh)
        rw [mem_range] at hi
        obtain ⟨x, hx, ex⟩ := aux_ivt (fun x => f x m) (i+1)
          (by have := hbd 0 m (by omega) (by omega); show f 0 m ≤ 1; omega) h2
          (fun j hj => by
            show f (j+1) m ≤ f j m + 1
            rcases hr j m (by omega) (by omega) with h' | h' <;> omega)
        beta_reduce at ex
        cases x with
        | zero =>
          have : (if f 0 m = 1 then 1 else 0 : ℕ) ≤ e2 :=
            Finset.single_le_sum (f := fun j => (if f 0 j = 1 then 1 else 0 : ℕ))
              (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
          rw [if_pos ex] at this
          omega
        | succ y =>
          have : (if f (y+1) m = 1 then 1 else 0 : ℕ) ≤ e1 :=
            Finset.single_le_sum (f := fun i => (if f (i+1) m = 1 then 1 else 0 : ℕ))
              (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
          rw [if_pos ex] at this
          omega
      have hm1 : 1 ≤ m := by omega
      rw [add_assoc B]
      exact aux_arith A B k (e1 + e2) m IH hkB hkm hm1 he

lemma key_count (n : ℕ) (f : ℕ → ℕ → ℕ)
    (hbd : ∀ i j, i < n → j < n → f i j ≤ i + j + 2 - n)
    (hr : ∀ i j, i + 1 < n → j < n → f (i + 1) j = f i j ∨ f (i + 1) j = f i j + 1)
    (hc : ∀ i j, i < n → j + 1 < n → f i (j + 1) = f i j ∨ f i (j + 1) = f i j + 1) :
    (n + 1) * ((range n ×ˢ range n).filter (fun p => 2 ≤ f p.1 p.2)).card
      ≤ (n - 1) * ((range n ×ˢ range n).filter (fun p => f p.1 p.2 ≠ 0)).card := by
  have h := aux_main n f hbd hr hc
  have e2 : ((range n ×ˢ range n).filter (fun p => 2 ≤ f p.1 p.2)).card
      = ∑ i ∈ range n, ∑ j ∈ range n, (if 2 ≤ f i j then 1 else 0 : ℕ) := by
    rw [Finset.card_filter, Finset.sum_product]
  have e1 : ((range n ×ˢ range n).filter (fun p => f p.1 p.2 ≠ 0)).card
      = (∑ i ∈ range n, ∑ j ∈ range n, (if f i j = 1 then 1 else 0 : ℕ))
        + ∑ i ∈ range n, ∑ j ∈ range n, (if 2 ≤ f i j then 1 else 0 : ℕ) := by
    rw [Finset.card_filter, Finset.sum_product, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    show (if f i j ≠ 0 then 1 else 0 : ℕ)
      = (if f i j = 1 then 1 else 0 : ℕ) + (if 2 ≤ f i j then 1 else 0 : ℕ)
    split_ifs <;> omega
  have fin : ∀ X Y : ℕ, 2 * X ≤ (n - 1) * Y → (n + 1) * X ≤ (n - 1) * (Y + X) := by
    intro X Y hXY
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      simp at hXY ⊢
      omega
    · have : n + 1 = (n - 1) + 2 := by omega
      rw [this, add_mul, mul_add]
      omega
  rw [e1, e2]
  exact fin _ _ h

lemma shift_good (n : ℕ) (f : ℕ → ℕ → ℕ)
    (hbd : ∀ i j, i < n + 1 → j < n + 1 → f i j ≤ i + j + 2 - (n + 1))
    (hr : ∀ i j, i + 1 < n + 1 → j < n + 1 →
      f (i + 1) j = f i j ∨ f (i + 1) j = f i j + 1)
    (hc : ∀ i j, i < n + 1 → j + 1 < n + 1 →
      f i (j + 1) = f i j ∨ f i (j + 1) = f i j + 1) :
    (∀ i j, i < n → j < n → f (i + 1) (j + 1) - 1 ≤ i + j + 2 - n) ∧
    (∀ i j, i + 1 < n → j < n →
      f (i + 1 + 1) (j + 1) - 1 = f (i + 1) (j + 1) - 1 ∨
      f (i + 1 + 1) (j + 1) - 1 = f (i + 1) (j + 1) - 1 + 1) ∧
    (∀ i j, i < n → j + 1 < n →
      f (i + 1) (j + 1 + 1) - 1 = f (i + 1) (j + 1) - 1 ∨
      f (i + 1) (j + 1 + 1) - 1 = f (i + 1) (j + 1) - 1 + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj
    have h := hbd (i + 1) (j + 1) (by omega) (by omega)
    omega
  · intro i j hi hj
    have h := hr (i + 1) (j + 1) (by omega) (by omega)
    omega
  · intro i j hi hj
    have h := hc (i + 1) (j + 1) (by omega) (by omega)
    omega

lemma sum_shift (n : ℕ) (f : ℕ → ℕ → ℕ)
    (hbd : ∀ i j, i < n + 1 → j < n + 1 → f i j ≤ i + j + 2 - (n + 1)) :
    ∑ p ∈ range (n + 1) ×ˢ range (n + 1), f p.1 p.2
      = ((range (n + 1) ×ˢ range (n + 1)).filter (fun p => f p.1 p.2 ≠ 0)).card
        + ∑ p ∈ range n ×ˢ range n, (f (p.1 + 1) (p.2 + 1) - 1) := by
  have h1 : ∑ p ∈ range (n + 1) ×ˢ range (n + 1), f p.1 p.2
      = ∑ p ∈ range (n + 1) ×ˢ range (n + 1),
        ((if f p.1 p.2 ≠ 0 then 1 else 0) + (f p.1 p.2 - 1)) :=
    sum_congr rfl (fun p _ => by split_ifs <;> omega)
  rw [h1, sum_add_distrib, ← card_filter]
  congr 1
  rw [sum_product, sum_product]
  dsimp only
  rw [sum_range_succ']
  have h0 : ∑ j ∈ range (n + 1), (f 0 j - 1) = 0 :=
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

lemma card_shift (n : ℕ) (f : ℕ → ℕ → ℕ)
    (hbd : ∀ i j, i < n + 1 → j < n + 1 → f i j ≤ i + j + 2 - (n + 1)) :
    ((range n ×ˢ range n).filter (fun p => f (p.1 + 1) (p.2 + 1) - 1 ≠ 0)).card
      = ((range (n + 1) ×ˢ range (n + 1)).filter (fun p => 2 ≤ f p.1 p.2)).card := by
  apply Finset.card_bij (fun p _ => (p.1 + 1, p.2 + 1))
  · intro p hp
    simp only [mem_filter, mem_product, mem_range] at hp ⊢
    refine ⟨⟨by omega, by omega⟩, by omega⟩
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  · intro b hb
    simp only [mem_filter, mem_product, mem_range] at hb
    obtain ⟨⟨h1, h2⟩, h3⟩ := hb
    have := hbd b.1 b.2 h1 h2
    have e1 : b.1 - 1 + 1 = b.1 := by omega
    have e2 : b.2 - 1 + 1 = b.2 := by omega
    refine ⟨(b.1 - 1, b.2 - 1), ?_, Prod.ext e1 e2⟩
    simp only [mem_filter, mem_product, mem_range, e1, e2]
    refine ⟨⟨by omega, by omega⟩, by omega⟩

lemma matrix_good (m : ℕ) (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (ha : ∀ (i j : Fin (m + 2)), (i : ℕ) + (j : ℕ) ≤ m → A i j = 0)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (f : ℕ → ℕ → ℕ)
    (hf : ∀ i j (hi : i < m + 2) (hj : j < m + 2), f i j = A ⟨i, hi⟩ ⟨j, hj⟩) :
    (∀ i j, i < m + 2 → j < m + 2 → f i j ≤ i + j + 2 - (m + 2)) ∧
    (∀ i j, i + 1 < m + 2 → j < m + 2 →
      f (i + 1) j = f i j ∨ f (i + 1) j = f i j + 1) ∧
    (∀ i j, i < m + 2 → j + 1 < m + 2 →
      f i (j + 1) = f i j ∨ f i (j + 1) = f i j + 1) := by
  have hR : ∀ i j, i + 1 < m + 2 → j < m + 2 →
      f (i + 1) j = f i j ∨ f (i + 1) j = f i j + 1 := by
    intro i j hi hj
    rw [hf (i + 1) j hi hj, hf i j (by omega) hj]
    exact hb ⟨i, by omega⟩ ⟨j, hj⟩
  have hC : ∀ i j, i < m + 2 → j + 1 < m + 2 →
      f i (j + 1) = f i j ∨ f i (j + 1) = f i j + 1 := by
    intro i j hi hj
    rw [hf i (j + 1) hi hj, hf i j hi (by omega)]
    exact hc ⟨i, hi⟩ ⟨j, by omega⟩
  refine ⟨?_, hR, hC⟩
  have key : ∀ s i j, i + j = s → i < m + 2 → j < m + 2 →
      f i j ≤ i + j + 2 - (m + 2) := by
    intro s
    induction s with
    | zero =>
      intro i j h hi hj
      have h0 : f i j = 0 := by
        rw [hf i j hi hj]
        exact ha ⟨i, hi⟩ ⟨j, hj⟩ (show i + j ≤ m by omega)
      omega
    | succ s ih =>
      intro i j h hi hj
      by_cases hle : i + j ≤ m
      · have h0 : f i j = 0 := by
          rw [hf i j hi hj]
          exact ha ⟨i, hi⟩ ⟨j, hj⟩ hle
        omega
      · rcases Nat.eq_zero_or_pos i with h0 | h0
        · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
          have h1 := hC i k hi hj
          have h2 := ih i k (by omega) hi (by omega)
          omega
        · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
          have h1 := hR k j hi hj
          have h2 := ih k j (by omega) (by omega) hj
          omega
  intro i j hi hj
  exact key _ i j rfl hi hj

lemma matrix_sum_card (m : ℕ) (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (f : ℕ → ℕ → ℕ)
    (hf : ∀ i j (hi : i < m + 2) (hj : j < m + 2), f i j = A ⟨i, hi⟩ ⟨j, hj⟩) :
    (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), A i j
      = ∑ p ∈ range (m + 2) ×ˢ range (m + 2), f p.1 p.2) ∧
    (#{p : Fin (m + 2) × Fin (m + 2) | A p.1 p.2 ≠ 0}
      = ((range (m + 2) ×ˢ range (m + 2)).filter (fun p => f p.1 p.2 ≠ 0)).card) := by
  constructor
  · rw [Finset.sum_product,
      ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (m + 2), f i j)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Fin.sum_univ_eq_sum_range (fun j => f i j)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact (hf i j i.2 j.2).symm
  · refine Finset.card_nbij (fun p => ((p.1 : ℕ), (p.2 : ℕ))) ?_ ?_ ?_
    · intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, mem_product,
        mem_range] at hp ⊢
      refine ⟨⟨p.1.2, p.2.2⟩, ?_⟩
      rw [hf _ _ p.1.2 p.2.2]
      exact hp
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    · intro q hq
      simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq] at hq
      obtain ⟨⟨h1, h2⟩, h3⟩ := hq
      refine ⟨(⟨q.1, h1⟩, ⟨q.2, h2⟩), ?_, rfl⟩
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      rw [← hf _ _ h1 h2]
      exact h3

theorem putnam_2025_b4
    (m : ℕ)
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (ha : ∀ (i j : Fin (m + 2)), (i : ℕ) + (j : ℕ) ≤ m → A i j = 0)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (S : ℕ)
    (hS : S = ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), A i j)
    (N : ℕ)
    (hN : N = #{p : Fin (m + 2) × Fin (m + 2) | A p.1 p.2 ≠ 0}) :
    3 * S ≤ (m + 4) * N := by
  have main : ∀ (n : ℕ) (f : ℕ → ℕ → ℕ),
      (∀ i j, i < n → j < n → f i j ≤ i + j + 2 - n) →
      (∀ i j, i + 1 < n → j < n → f (i + 1) j = f i j ∨ f (i + 1) j = f i j + 1) →
      (∀ i j, i < n → j + 1 < n → f i (j + 1) = f i j ∨ f i (j + 1) = f i j + 1) →
      3 * ∑ p ∈ range n ×ˢ range n, f p.1 p.2
        ≤ (n + 2) * ((range n ×ˢ range n).filter (fun p => f p.1 p.2 ≠ 0)).card := by
    intro n
    induction n with
    | zero => intro f _ _ _; simp
    | succ n ih =>
      intro f hbd hr hc
      obtain ⟨g1, g2, g3⟩ := shift_good n f hbd hr hc
      have h1 : 3 * ∑ p ∈ range n ×ˢ range n, (f (p.1 + 1) (p.2 + 1) - 1)
          ≤ (n + 2) * ((range n ×ˢ range n).filter
              (fun p => f (p.1 + 1) (p.2 + 1) - 1 ≠ 0)).card :=
        ih (fun i j => f (i + 1) (j + 1) - 1) g1 g2 g3
      have h2 := key_count (n + 1) f hbd hr hc
      rw [card_shift n f hbd] at h1
      rw [sum_shift n f hbd]
      simp only [Nat.add_sub_cancel] at h2
      nlinarith [h1, h2]
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ → ℕ,
      ∀ i j (hi : i < m + 2) (hj : j < m + 2), f i j = A ⟨i, hi⟩ ⟨j, hj⟩ :=
    ⟨fun i j => if h : i < m + 2 ∧ j < m + 2 then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0,
      fun i j hi hj => by simp [hi, hj]⟩
  obtain ⟨h1, h2, h3⟩ := matrix_good m A ha hb hc f hf
  have key := main (m + 2) f h1 h2 h3
  obtain ⟨hsum, hcard⟩ := matrix_sum_card m A f hf
  rw [hS, hN, hsum, hcard]
  have e : m + 2 + 2 = m + 4 := by omega
  rw [e] at key
  exact key

#print axioms putnam_2025_b4
