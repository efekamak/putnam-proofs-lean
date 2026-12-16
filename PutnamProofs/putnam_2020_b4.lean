import Mathlib

open Filter Topology Set

-- The answer below is PutnamBench's reference answer, given to the prover.
noncomputable abbrev putnam_2020_b4_solution : ℝ := 1 / 4040
/--
Let $n$ be a positive integer, and let $V_n$ be the set of integer $(2n+1)$-tuples $\mathbf{v} = (s_0, s_1, \cdots, s_{2n-1}, s_{2n})$ for which $s_0 = s_{2n} = 0$ and $|s_j - s_{j-1}| = 1$ for $j=1,2,\cdots,2n$. Define \[ q(\mathbf{v}) = 1 + \sum_{j=1}^{2n-1} 3^{s_j}, \] and let $M(n)$ be the average of $\frac{1}{q(\mathbf{v})}$ over all $\mathbf{v} \in V_n$. Evaluate $M(2020)$.
-/
-- partial-sum path of a ±1 step sequence
def path (n : ℕ) (ε : Fin (2 * n) → ℤ) : ℕ → ℤ :=
  fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n) => (i : ℕ) < j), ε i

-- balanced ±1 step sequences of length 2n
def S (n : ℕ) : Finset (Fin (2 * n) → ℤ) :=
  (Fintype.piFinset fun _ => ({1, -1} : Finset ℤ)).filter (fun ε => ∑ i, ε i = 0)

lemma V_sum (n : ℕ) (g : (ℕ → ℤ) → ℝ) :
    ∑' v : {s : ℕ → ℤ | s 0 = 0 ∧ (∀ j ≥ 2 * n, s j = 0) ∧
        (∀ j ∈ Icc 1 (2 * n), |s j - s (j - 1)| = 1)}, g v
      = ∑ ε ∈ S n, g (path n ε) := by
  classical
  have key : ∀ (ε : Fin (2*n) → ℤ) (i : Fin (2*n)),
      path n ε ((i:ℕ)+1) = path n ε i + ε i := by
    intro ε i
    unfold path
    have : (Finset.univ.filter (fun k : Fin (2*n) => (k:ℕ) < (i:ℕ)+1))
        = insert i (Finset.univ.filter (fun k : Fin (2*n) => (k:ℕ) < i)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [this, Finset.sum_insert (by simp)]
    ring
  have key2 : ∀ (ε : Fin (2*n) → ℤ) (j : ℕ), 2*n ≤ j → path n ε j = ∑ i, ε i := by
    intro ε j hj
    unfold path
    have : Finset.univ.filter (fun i : Fin (2*n) => (i:ℕ) < j) = Finset.univ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := k.2
      omega
    rw [this]
  have key0 : ∀ ε : Fin (2*n) → ℤ, path n ε 0 = 0 := by
    intro ε
    simp [path]
  have hinj : Function.Injective (path n) := by
    intro ε ε' h
    funext i
    have h1 := key ε i
    have h2 := key ε' i
    have h3 := congrFun h ((i:ℕ)+1)
    have h4 := congrFun h (i:ℕ)
    linarith
  have hset : {s : ℕ → ℤ | s 0 = 0 ∧ (∀ j ≥ 2 * n, s j = 0) ∧
        (∀ j ∈ Icc 1 (2 * n), |s j - s (j - 1)| = 1)}
      = ↑((S n).image (path n)) := by
    ext s
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨h0, hge, hstep⟩
      obtain ⟨ε, hε'⟩ : ∃ ε : Fin (2*n) → ℤ, ∀ i : Fin (2*n), ε i = s ((i:ℕ)+1) - s i :=
        ⟨_, fun i => rfl⟩
      have hε : ∀ i : Fin (2*n), ε i = 1 ∨ ε i = -1 := by
        intro i
        have h1 := hstep ((i:ℕ)+1) ⟨by omega, by have := i.2; omega⟩
        rw [Nat.add_sub_cancel] at h1
        rw [hε' i]
        exact (abs_eq (by norm_num)).mp h1
      have hp : ∀ j, j ≤ 2*n → path n ε j = s j := by
        intro j
        induction j with
        | zero => intro _; rw [key0, h0]
        | succ k ih =>
          intro hk
          have h2 : path n ε (k+1) = path n ε k + ε ⟨k, by omega⟩ := key ε ⟨k, by omega⟩
          rw [h2, ih (by omega), hε' ⟨k, by omega⟩]
          show s k + (s (k+1) - s k) = s (k+1)
          ring
      have hsum : ∑ i, ε i = 0 := by
        rw [← key2 ε (2*n) le_rfl, hp _ le_rfl]
        exact hge _ le_rfl
      have hmemS : ε ∈ S n := by
        simp only [S, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i => ?_, hsum⟩
        have := hε i
        simpa using this
      refine ⟨ε, hmemS, ?_⟩
      funext j
      by_cases hj : j ≤ 2*n
      · exact hp j hj
      · rw [key2 ε j (by omega), hsum, hge j (by omega)]
    · rintro ⟨ε, hε, rfl⟩
      simp only [S, Finset.mem_filter, Fintype.mem_piFinset] at hε
      obtain ⟨hmem, hsum⟩ := hε
      refine ⟨key0 ε, fun j hj => by rw [key2 ε j hj, hsum], fun j hj => ?_⟩
      obtain ⟨hj1, hj2⟩ := hj
      obtain ⟨k, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
      rw [Nat.add_sub_cancel]
      have h2 : path n ε (k+1) = path n ε k + ε ⟨k, by omega⟩ := key ε ⟨k, by omega⟩
      rw [h2]
      have h3 := hmem ⟨k, by omega⟩
      simp at h3
      rcases h3 with h | h <;> simp [h]
  rw [hset, Finset.tsum_subtype' ((S n).image (path n)) g,
    Finset.sum_image (fun a _ b _ h => hinj h)]

lemma V_card (n : ℕ) :
    ({s : ℕ → ℤ | s 0 = 0 ∧ (∀ j ≥ 2 * n, s j = 0) ∧
        (∀ j ∈ Icc 1 (2 * n), |s j - s (j - 1)| = 1)} : Set (ℕ → ℤ)).ncard
      = (S n).card := by
  have h := V_sum n (fun _ => (1:ℝ))
  rw [tsum_const, Nat.card_coe_set_eq] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

lemma S_card_pos (n : ℕ) : 0 < (S n).card := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range (2 * m), (if i % 2 = 0 then (1:ℤ) else -1) = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      have h1 : (2 * k) % 2 = 0 := by omega
      have h2 : ¬ ((2 * k + 1) % 2 = 0) := by omega
      simp [h1, h2]
  apply Finset.card_pos.mpr
  refine ⟨fun i => if (i : ℕ) % 2 = 0 then 1 else -1, ?_⟩
  unfold S
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hi : (i : ℕ) % 2 = 0 <;> simp [hi]
  · exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => if i % 2 = 0 then (1:ℤ) else -1) (2 * n)).trans (h n)

lemma key_identity (n : ℕ) (hn : 1 ≤ n) :
    ∑ ε ∈ S n, (1 : ℝ) / (1 + ∑ j ∈ Finset.Icc 1 (2 * n - 1), (3 : ℝ) ^ (path n ε j))
      = ((S n).card : ℝ) / (2 * (n : ℝ)) := by
  have hN : 0 < 2 * n := by omega
  have hshift : ∀ (M : Type) [inst : AddCommGroup M] (f : ℕ → M), (∀ j, f (2 * n + j) = f j) →
      ∀ k, ∑ j ∈ Finset.range (2 * n), f (j + k) = ∑ j ∈ Finset.range (2 * n), f j := by
    intro M inst f hf k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : ∑ j ∈ Finset.range (2 * n + 1), f (j + k)
          = ∑ j ∈ Finset.range (2 * n), f (j + k) + f (2 * n + k) :=
        Finset.sum_range_succ (fun j => f (j + k)) (2 * n)
      have h2 : ∑ j ∈ Finset.range (2 * n + 1), f (j + k)
          = ∑ j ∈ Finset.range (2 * n), f (j + 1 + k) + f (0 + k) :=
        Finset.sum_range_succ' (fun j => f (j + k)) (2 * n)
      have h3 : f (2 * n + k) = f k := hf k
      have h5 : f (0 + k) = f k := by rw [Nat.zero_add]
      have h7 := h2.symm.trans h1
      rw [h5, h3] at h7
      have h8 := add_right_cancel h7
      have h4 : ∑ j ∈ Finset.range (2 * n), f (j + (k + 1))
          = ∑ j ∈ Finset.range (2 * n), f (j + 1 + k) :=
        Finset.sum_congr rfl (fun j _ => by congr 1; omega)
      rw [h4, h8, ih]
  obtain ⟨E, hE⟩ : ∃ E : (Fin (2 * n) → ℤ) → ℕ → ℤ, ∀ (ε : Fin (2 * n) → ℤ) (i : ℕ),
      E ε i = ε ⟨i % (2 * n), Nat.mod_lt _ hN⟩ :=
    ⟨fun ε i => ε ⟨i % (2 * n), Nat.mod_lt _ hN⟩, fun _ _ => rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ → (Fin (2 * n) → ℤ) → (Fin (2 * n) → ℤ),
      ∀ (k : ℕ) (ε : Fin (2 * n) → ℤ) (i : Fin (2 * n)),
      R k ε i = ε ⟨((i : ℕ) + k) % (2 * n), Nat.mod_lt _ hN⟩ :=
    ⟨fun k ε i => ε ⟨((i : ℕ) + k) % (2 * n), Nat.mod_lt _ hN⟩, fun _ _ _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : (Fin (2 * n) → ℤ) → ℕ → ℤ, ∀ (ε : Fin (2 * n) → ℤ) (j : ℕ),
      P ε j = ∑ i ∈ Finset.range j, E ε i :=
    ⟨fun ε j => ∑ i ∈ Finset.range j, E ε i, fun _ _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : (Fin (2 * n) → ℤ) → ℝ, ∀ ε : Fin (2 * n) → ℤ,
      Q ε = ∑ j ∈ Finset.range (2 * n), (3 : ℝ) ^ (P ε j) :=
    ⟨fun ε => ∑ j ∈ Finset.range (2 * n), (3 : ℝ) ^ (P ε j), fun _ => rfl⟩
  have hE1 : ∀ (ε : Fin (2 * n) → ℤ) (j : ℕ), E ε (2 * n + j) = E ε j := by
    intro ε j
    simp only [hE]
    exact congrArg ε (Fin.ext (Nat.add_mod_left (2 * n) j))
  have hE2 : ∀ (ε : Fin (2 * n) → ℤ) (i : Fin (2 * n)), E ε (i : ℕ) = ε i := by
    intro ε i
    simp only [hE]
    exact congrArg ε (Fin.ext (Nat.mod_eq_of_lt i.2))
  have hE3 : ∀ (k : ℕ) (ε : Fin (2 * n) → ℤ) (i : ℕ), E (R k ε) i = E ε (i + k) := by
    intro k ε i
    simp only [hE, hR]
    exact congrArg ε (Fin.ext (Nat.mod_add_mod i (2 * n) k))
  have hRR : ∀ (k m : ℕ) (ε : Fin (2 * n) → ℤ), R k (R m ε) = R (m + k) ε := by
    intro k m ε
    funext i
    simp only [hR]
    have h : (((i : ℕ) + k) % (2 * n) + m) % (2 * n) = ((i : ℕ) + (m + k)) % (2 * n) := by
      rw [Nat.mod_add_mod, show (i : ℕ) + k + m = (i : ℕ) + (m + k) by omega]
    exact congrArg ε (Fin.ext h)
  have hRN : ∀ (ε : Fin (2 * n) → ℤ), R (2 * n) ε = ε := by
    intro ε
    funext i
    simp only [hR]
    have h : ((i : ℕ) + 2 * n) % (2 * n) = i := by
      rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt i.2
    exact congrArg ε (Fin.ext h)
  have hsum0 : ∀ ε ∈ S n, ∑ i, ε i = 0 := by
    intro ε hε
    simp only [S, Finset.mem_filter] at hε
    exact hε.2
  have hsumext : ∀ ε : Fin (2 * n) → ℤ,
      ∑ i : Fin (2 * n), ε i = ∑ m ∈ Finset.range (2 * n), E ε m := by
    intro ε
    calc ∑ i : Fin (2 * n), ε i = ∑ i : Fin (2 * n), E ε (i : ℕ) :=
          Finset.sum_congr rfl (fun i _ => (hE2 ε i).symm)
      _ = ∑ m ∈ Finset.range (2 * n), E ε m := Fin.sum_univ_eq_sum_range (E ε) (2 * n)
  have hPper : ∀ ε : Fin (2 * n) → ℤ, ∑ i, ε i = 0 → ∀ j, P ε (2 * n + j) = P ε j := by
    intro ε hε j
    rw [hP, hP, Finset.sum_range_add]
    have h2 : ∑ x ∈ Finset.range (2 * n), E ε x = 0 := by
      rw [← hsumext ε]; exact hε
    rw [h2, zero_add]
    exact Finset.sum_congr rfl (fun x _ => hE1 ε x)
  have hProt : ∀ (ε : Fin (2 * n) → ℤ) (k j : ℕ), P (R k ε) j = P ε (k + j) - P ε k := by
    intro ε k j
    simp only [hP]
    rw [Finset.sum_range_add]
    have h : ∑ x ∈ Finset.range j, E (R k ε) x = ∑ x ∈ Finset.range j, E ε (k + x) :=
      Finset.sum_congr rfl (fun x _ => by rw [hE3, Nat.add_comm x k])
    rw [h]; ring
  have hpath : ∀ (ε : Fin (2 * n) → ℤ) (j : ℕ), j ≤ 2 * n → path n ε j = P ε j := by
    intro ε j hj
    rw [hP]
    calc path n ε j = ∑ i : Fin (2 * n), if (i : ℕ) < j then ε i else 0 := by
          simp only [path, Finset.sum_filter]
      _ = ∑ i : Fin (2 * n), (fun m : ℕ => if m < j then E ε m else 0) (i : ℕ) :=
          Finset.sum_congr rfl (fun i _ => by simp only [hE2 ε i])
      _ = ∑ m ∈ Finset.range (2 * n), if m < j then E ε m else 0 :=
          Fin.sum_univ_eq_sum_range (fun m : ℕ => if m < j then E ε m else 0) (2 * n)
      _ = ∑ m ∈ Finset.range j, E ε m := by
          have h : Finset.range j = (Finset.range (2 * n)).filter (fun m => m < j) := by
            ext m
            simp only [Finset.mem_range, Finset.mem_filter]
            omega
          rw [h, Finset.sum_filter]
  have hden : ∀ ε : Fin (2 * n) → ℤ,
      1 + ∑ j ∈ Finset.Icc 1 (2 * n - 1), (3 : ℝ) ^ (path n ε j) = Q ε := by
    intro ε
    rw [hQ]
    have h0 : P ε 0 = 0 := by rw [hP]; simp
    have hI : Finset.Icc 1 (2 * n - 1) = Finset.Ico 1 (2 * n) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hI, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN, h0]
    simp only [zpow_zero, zero_add]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [hpath ε j (by omega)]
  have hQpos : ∀ ε : Fin (2 * n) → ℤ, 0 < Q ε := by
    intro ε
    rw [hQ]
    exact Finset.sum_pos (fun j _ => by positivity) ⟨0, Finset.mem_range.mpr hN⟩
  have hQrot : ∀ ε : Fin (2 * n) → ℤ, ∑ i, ε i = 0 → ∀ k : ℕ,
      Q (R k ε) = Q ε / (3 : ℝ) ^ (P ε k) := by
    intro ε hε k
    have hper : ∀ j, (3 : ℝ) ^ (P ε (2 * n + j)) = (3 : ℝ) ^ (P ε j) :=
      fun j => by rw [hPper ε hε j]
    have hs : ∑ j ∈ Finset.range (2 * n), (3 : ℝ) ^ (P ε (j + k))
        = ∑ j ∈ Finset.range (2 * n), (3 : ℝ) ^ (P ε j) :=
      hshift ℝ (fun m : ℕ => (3 : ℝ) ^ (P ε m)) hper k
    rw [hQ, hQ, ← hs, Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hProt, zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), Nat.add_comm k j]
  have hmem : ∀ ε ∈ S n, ∀ k : ℕ, R k ε ∈ S n := by
    intro ε hε k
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset] at hε ⊢
    obtain ⟨h1, h2⟩ := hε
    refine ⟨fun i => ?_, ?_⟩
    · rw [hR]; exact h1 _
    · have h3 : ∑ i, R k ε i = ∑ i, ε i := by
        rw [hsumext (R k ε), hsumext ε]
        exact (Finset.sum_congr rfl (fun m _ => hE3 k ε m)).trans (hshift ℤ (E ε) (hE1 ε) k)
      rw [h3]; exact h2
  have hperm : ∀ (g : (Fin (2 * n) → ℤ) → ℝ) (k : ℕ), k ≤ 2 * n →
      ∑ ε ∈ S n, g (R k ε) = ∑ ε ∈ S n, g ε := by
    intro g k hk
    refine Finset.sum_nbij' (R k) (R (2 * n - k)) ?_ ?_ ?_ ?_ ?_
    · intro ε hε; exact hmem ε hε k
    · intro ε hε; exact hmem ε hε _
    · intro ε _; rw [hRR, show k + (2 * n - k) = 2 * n by omega, hRN]
    · intro ε _; rw [hRR, show 2 * n - k + k = 2 * n by omega, hRN]
    · intro ε _; rfl
  have key1 : ∀ ε ∈ S n, ∑ k ∈ Finset.range (2 * n), 1 / Q (R k ε) = 1 := by
    intro ε hε
    have hs := hsum0 ε hε
    have h : ∀ k ∈ Finset.range (2 * n), 1 / Q (R k ε) = (3 : ℝ) ^ (P ε k) / Q ε := by
      intro k _
      rw [hQrot ε hs k, one_div_div]
    rw [Finset.sum_congr rfl h, ← Finset.sum_div, ← hQ ε, div_self (hQpos ε).ne']
  have hmain : ∑ k ∈ Finset.range (2 * n), ∑ ε ∈ S n, 1 / Q (R k ε) = ((S n).card : ℝ) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl key1]
    simp
  have hk : ∀ k ∈ Finset.range (2 * n),
      ∑ ε ∈ S n, 1 / Q (R k ε) = ∑ ε ∈ S n, 1 / Q ε := by
    intro k hk
    exact hperm (fun ε => 1 / Q ε) k (by have := Finset.mem_range.mp hk; omega)
  rw [Finset.sum_congr rfl hk] at hmain
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hmain
  have hfinal : ∑ ε ∈ S n, (1 : ℝ) / (1 + ∑ j ∈ Finset.Icc 1 (2 * n - 1), (3 : ℝ) ^ (path n ε j))
      = ∑ ε ∈ S n, 1 / Q ε :=
    Finset.sum_congr rfl (fun ε _ => by rw [hden ε])
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hne : (2 * (n : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < 2 * (n : ℝ) := by linarith
    exact this.ne'
  rw [hfinal, eq_div_iff hne]
  push_cast at hmain
  linarith

theorem putnam_2020_b4
    (V : ℕ → Set (ℕ → ℤ))
    (q : ℕ → (ℕ → ℤ) → ℝ)
    (M : ℕ → ℝ)
    (hV : V = fun n ↦ ({s : ℕ → ℤ | s 0 = 0 ∧ (∀ j ≥ 2 * n, s j = 0) ∧ (∀ j ∈ Icc 1 (2 * n), |s j - s (j - 1)| = 1)}))
    (hq : q = fun n s ↦ 1 + ∑ j ∈ Finset.Icc 1 (2 * n - 1), 3 ^ (s j))
    (hM : M = fun n ↦ (∑' v : V n, 1 / (q n v)) / (V n).ncard)
    : (M 2020 = putnam_2020_b4_solution) := by
  subst hV hq hM
  have h1 := V_sum 2020
    (fun v : ℕ → ℤ => (1 : ℝ) / (1 + ∑ j ∈ Finset.Icc 1 (2 * 2020 - 1), (3 : ℝ) ^ (v j)))
  have h2 := V_card 2020
  have h3 := key_identity 2020 (by norm_num)
  have h4 : ((S 2020).card : ℝ) ≠ 0 := by
    have := S_card_pos 2020
    exact_mod_cast this.ne'
  beta_reduce at h1 ⊢
  rw [h1, h2, h3]
  unfold putnam_2020_b4_solution
  rw [div_div, div_eq_div_iff (mul_ne_zero (by norm_num) h4) (by norm_num)]
  push_cast
  ring

#print axioms putnam_2020_b4
