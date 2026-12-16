import Mathlib

open Filter Topology Set

-- The answer below is PutnamBench's reference answer, given to the prover.
noncomputable abbrev putnam_2020_b4_solution : â„ := 1 / 4040
/--
Let $n$ be a positive integer, and let $V_n$ be the set of integer $(2n+1)$-tuples $\mathbf{v} = (s_0, s_1, \cdots, s_{2n-1}, s_{2n})$ for which $s_0 = s_{2n} = 0$ and $|s_j - s_{j-1}| = 1$ for $j=1,2,\cdots,2n$. Define \[ q(\mathbf{v}) = 1 + \sum_{j=1}^{2n-1} 3^{s_j}, \] and let $M(n)$ be the average of $\frac{1}{q(\mathbf{v})}$ over all $\mathbf{v} \in V_n$. Evaluate $M(2020)$.
-/
-- partial-sum path of a Â±1 step sequence
def path (n : â„•) (Îµ : Fin (2 * n) â†’ â„¤) : â„• â†’ â„¤ :=
  fun j => âˆ‘ i âˆˆ Finset.univ.filter (fun i : Fin (2 * n) => (i : â„•) < j), Îµ i

-- balanced Â±1 step sequences of length 2n
def S (n : â„•) : Finset (Fin (2 * n) â†’ â„¤) :=
  (Fintype.piFinset fun _ => ({1, -1} : Finset â„¤)).filter (fun Îµ => âˆ‘ i, Îµ i = 0)

lemma V_sum (n : â„•) (g : (â„• â†’ â„¤) â†’ â„) :
    âˆ‘' v : {s : â„• â†’ â„¤ | s 0 = 0 âˆ§ (âˆ€ j â‰¥ 2 * n, s j = 0) âˆ§
        (âˆ€ j âˆˆ Icc 1 (2 * n), |s j - s (j - 1)| = 1)}, g v
      = âˆ‘ Îµ âˆˆ S n, g (path n Îµ) := by
  classical
  have key : âˆ€ (Îµ : Fin (2*n) â†’ â„¤) (i : Fin (2*n)),
      path n Îµ ((i:â„•)+1) = path n Îµ i + Îµ i := by
    intro Îµ i
    unfold path
    have : (Finset.univ.filter (fun k : Fin (2*n) => (k:â„•) < (i:â„•)+1))
        = insert i (Finset.univ.filter (fun k : Fin (2*n) => (k:â„•) < i)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [this, Finset.sum_insert (by simp)]
    ring
  have key2 : âˆ€ (Îµ : Fin (2*n) â†’ â„¤) (j : â„•), 2*n â‰¤ j â†’ path n Îµ j = âˆ‘ i, Îµ i := by
    intro Îµ j hj
    unfold path
    have : Finset.univ.filter (fun i : Fin (2*n) => (i:â„•) < j) = Finset.univ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := k.2
      omega
    rw [this]
  have key0 : âˆ€ Îµ : Fin (2*n) â†’ â„¤, path n Îµ 0 = 0 := by
    intro Îµ
    simp [path]
  have hinj : Function.Injective (path n) := by
    intro Îµ Îµ' h
    funext i
    have h1 := key Îµ i
    have h2 := key Îµ' i
    have h3 := congrFun h ((i:â„•)+1)
    have h4 := congrFun h (i:â„•)
    linarith
  have hset : {s : â„• â†’ â„¤ | s 0 = 0 âˆ§ (âˆ€ j â‰¥ 2 * n, s j = 0) âˆ§
        (âˆ€ j âˆˆ Icc 1 (2 * n), |s j - s (j - 1)| = 1)}
      = â†‘((S n).image (path n)) := by
    ext s
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_image]
    constructor
    Â· rintro âŸ¨h0, hge, hstepâŸ©
      obtain âŸ¨Îµ, hÎµ'âŸ© : âˆƒ Îµ : Fin (2*n) â†’ â„¤, âˆ€ i : Fin (2*n), Îµ i = s ((i:â„•)+1) - s i :=
        âŸ¨_, fun i => rflâŸ©
      have hÎµ : âˆ€ i : Fin (2*n), Îµ i = 1 âˆ¨ Îµ i = -1 := by
        intro i
        have h1 := hstep ((i:â„•)+1) âŸ¨by omega, by have := i.2; omegaâŸ©
        rw [Nat.add_sub_cancel] at h1
        rw [hÎµ' i]
        exact (abs_eq (by norm_num)).mp h1
      have hp : âˆ€ j, j â‰¤ 2*n â†’ path n Îµ j = s j := by
        intro j
        induction j with
        | zero => intro _; rw [key0, h0]
        | succ k ih =>
          intro hk
          have h2 : path n Îµ (k+1) = path n Îµ k + Îµ âŸ¨k, by omegaâŸ© := key Îµ âŸ¨k, by omegaâŸ©
          rw [h2, ih (by omega), hÎµ' âŸ¨k, by omegaâŸ©]
          show s k + (s (k+1) - s k) = s (k+1)
          ring
      have hsum : âˆ‘ i, Îµ i = 0 := by
        rw [â† key2 Îµ (2*n) le_rfl, hp _ le_rfl]
        exact hge _ le_rfl
      have hmemS : Îµ âˆˆ S n := by
        simp only [S, Finset.mem_filter, Fintype.mem_piFinset]
        refine âŸ¨fun i => ?_, hsumâŸ©
        have := hÎµ i
        simpa using this
      refine âŸ¨Îµ, hmemS, ?_âŸ©
      funext j
      by_cases hj : j â‰¤ 2*n
      Â· exact hp j hj
      Â· rw [key2 Îµ j (by omega), hsum, hge j (by omega)]
    Â· rintro âŸ¨Îµ, hÎµ, rflâŸ©
      simp only [S, Finset.mem_filter, Fintype.mem_piFinset] at hÎµ
      obtain âŸ¨hmem, hsumâŸ© := hÎµ
      refine âŸ¨key0 Îµ, fun j hj => by rw [key2 Îµ j hj, hsum], fun j hj => ?_âŸ©
      obtain âŸ¨hj1, hj2âŸ© := hj
      obtain âŸ¨k, rflâŸ© : âˆƒ k, j = k+1 := âŸ¨j-1, by omegaâŸ©
      rw [Nat.add_sub_cancel]
      have h2 : path n Îµ (k+1) = path n Îµ k + Îµ âŸ¨k, by omegaâŸ© := key Îµ âŸ¨k, by omegaâŸ©
      rw [h2]
      have h3 := hmem âŸ¨k, by omegaâŸ©
      simp at h3
      rcases h3 with h | h <;> simp [h]
  rw [hset, Finset.tsum_subtype' ((S n).image (path n)) g,
    Finset.sum_image (fun a _ b _ h => hinj h)]

lemma V_card (n : â„•) :
    ({s : â„• â†’ â„¤ | s 0 = 0 âˆ§ (âˆ€ j â‰¥ 2 * n, s j = 0) âˆ§
        (âˆ€ j âˆˆ Icc 1 (2 * n), |s j - s (j - 1)| = 1)} : Set (â„• â†’ â„¤)).ncard
      = (S n).card := by
  have h := V_sum n (fun _ => (1:â„))
  rw [tsum_const, Nat.card_coe_set_eq] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

lemma S_card_pos (n : â„•) : 0 < (S n).card := by
  have h : âˆ€ m : â„•, âˆ‘ i âˆˆ Finset.range (2 * m), (if i % 2 = 0 then (1:â„¤) else -1) = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      have h1 : (2 * k) % 2 = 0 := by omega
      have h2 : Â¬ ((2 * k + 1) % 2 = 0) := by omega
      simp [h1, h2]
  apply Finset.card_pos.mpr
  refine âŸ¨fun i => if (i : â„•) % 2 = 0 then 1 else -1, ?_âŸ©
  unfold S
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine âŸ¨fun i => ?_, ?_âŸ©
  Â· by_cases hi : (i : â„•) % 2 = 0 <;> simp [hi]
  Â· exact (Fin.sum_univ_eq_sum_range (fun i : â„• => if i % 2 = 0 then (1:â„¤) else -1) (2 * n)).trans (h n)

lemma key_identity (n : â„•) (hn : 1 â‰¤ n) :
    âˆ‘ Îµ âˆˆ S n, (1 : â„) / (1 + âˆ‘ j âˆˆ Finset.Icc 1 (2 * n - 1), (3 : â„) ^ (path n Îµ j))
      = ((S n).card : â„) / (2 * (n : â„)) := by
  have hN : 0 < 2 * n := by omega
  have hshift : âˆ€ (M : Type) [inst : AddCommGroup M] (f : â„• â†’ M), (âˆ€ j, f (2 * n + j) = f j) â†’
      âˆ€ k, âˆ‘ j âˆˆ Finset.range (2 * n), f (j + k) = âˆ‘ j âˆˆ Finset.range (2 * n), f j := by
    intro M inst f hf k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : âˆ‘ j âˆˆ Finset.range (2 * n + 1), f (j + k)
          = âˆ‘ j âˆˆ Finset.range (2 * n), f (j + k) + f (2 * n + k) :=
        Finset.sum_range_succ (fun j => f (j + k)) (2 * n)
      have h2 : âˆ‘ j âˆˆ Finset.range (2 * n + 1), f (j + k)
          = âˆ‘ j âˆˆ Finset.range (2 * n), f (j + 1 + k) + f (0 + k) :=
        Finset.sum_range_succ' (fun j => f (j + k)) (2 * n)
      have h3 : f (2 * n + k) = f k := hf k
      have h5 : f (0 + k) = f k := by rw [Nat.zero_add]
      have h7 := h2.symm.trans h1
      rw [h5, h3] at h7
      have h8 := add_right_cancel h7
      have h4 : âˆ‘ j âˆˆ Finset.range (2 * n), f (j + (k + 1))
          = âˆ‘ j âˆˆ Finset.range (2 * n), f (j + 1 + k) :=
        Finset.sum_congr rfl (fun j _ => by congr 1; omega)
      rw [h4, h8, ih]
  obtain âŸ¨E, hEâŸ© : âˆƒ E : (Fin (2 * n) â†’ â„¤) â†’ â„• â†’ â„¤, âˆ€ (Îµ : Fin (2 * n) â†’ â„¤) (i : â„•),
      E Îµ i = Îµ âŸ¨i % (2 * n), Nat.mod_lt _ hNâŸ© :=
    âŸ¨fun Îµ i => Îµ âŸ¨i % (2 * n), Nat.mod_lt _ hNâŸ©, fun _ _ => rflâŸ©
  obtain âŸ¨R, hRâŸ© : âˆƒ R : â„• â†’ (Fin (2 * n) â†’ â„¤) â†’ (Fin (2 * n) â†’ â„¤),
      âˆ€ (k : â„•) (Îµ : Fin (2 * n) â†’ â„¤) (i : Fin (2 * n)),
      R k Îµ i = Îµ âŸ¨((i : â„•) + k) % (2 * n), Nat.mod_lt _ hNâŸ© :=
    âŸ¨fun k Îµ i => Îµ âŸ¨((i : â„•) + k) % (2 * n), Nat.mod_lt _ hNâŸ©, fun _ _ _ => rflâŸ©
  obtain âŸ¨P, hPâŸ© : âˆƒ P : (Fin (2 * n) â†’ â„¤) â†’ â„• â†’ â„¤, âˆ€ (Îµ : Fin (2 * n) â†’ â„¤) (j : â„•),
      P Îµ j = âˆ‘ i âˆˆ Finset.range j, E Îµ i :=
    âŸ¨fun Îµ j => âˆ‘ i âˆˆ Finset.range j, E Îµ i, fun _ _ => rflâŸ©
  obtain âŸ¨Q, hQâŸ© : âˆƒ Q : (Fin (2 * n) â†’ â„¤) â†’ â„, âˆ€ Îµ : Fin (2 * n) â†’ â„¤,
      Q Îµ = âˆ‘ j âˆˆ Finset.range (2 * n), (3 : â„) ^ (P Îµ j) :=
    âŸ¨fun Îµ => âˆ‘ j âˆˆ Finset.range (2 * n), (3 : â„) ^ (P Îµ j), fun _ => rflâŸ©
  have hE1 : âˆ€ (Îµ : Fin (2 * n) â†’ â„¤) (j : â„•), E Îµ (2 * n + j) = E Îµ j := by
    intro Îµ j
    simp only [hE]
    exact congrArg Îµ (Fin.ext (Nat.add_mod_left (2 * n) j))
  have hE2 : âˆ€ (Îµ : Fin (2 * n) â†’ â„¤) (i : Fin (2 * n)), E Îµ (i : â„•) = Îµ i := by
    intro Îµ i
    simp only [hE]
    exact congrArg Îµ (Fin.ext (Nat.mod_eq_of_lt i.2))
  have hE3 : âˆ€ (k : â„•) (Îµ : Fin (2 * n) â†’ â„¤) (i : â„•), E (R k Îµ) i = E Îµ (i + k) := by
    intro k Îµ i
    simp only [hE, hR]
    exact congrArg Îµ (Fin.ext (Nat.mod_add_mod i (2 * n) k))
  have hRR : âˆ€ (k m : â„•) (Îµ : Fin (2 * n) â†’ â„¤), R k (R m Îµ) = R (m + k) Îµ := by
    intro k m Îµ
    funext i
    simp only [hR]
    have h : (((i : â„•) + k) % (2 * n) + m) % (2 * n) = ((i : â„•) + (m + k)) % (2 * n) := by
      rw [Nat.mod_add_mod, show (i : â„•) + k + m = (i : â„•) + (m + k) by omega]
    exact congrArg Îµ (Fin.ext h)
  have hRN : âˆ€ (Îµ : Fin (2 * n) â†’ â„¤), R (2 * n) Îµ = Îµ := by
    intro Îµ
    funext i
    simp only [hR]
    have h : ((i : â„•) + 2 * n) % (2 * n) = i := by
      rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt i.2
    exact congrArg Îµ (Fin.ext h)
  have hsum0 : âˆ€ Îµ âˆˆ S n, âˆ‘ i, Îµ i = 0 := by
    intro Îµ hÎµ
    simp only [S, Finset.mem_filter] at hÎµ
    exact hÎµ.2
  have hsumext : âˆ€ Îµ : Fin (2 * n) â†’ â„¤,
      âˆ‘ i : Fin (2 * n), Îµ i = âˆ‘ m âˆˆ Finset.range (2 * n), E Îµ m := by
    intro Îµ
    calc âˆ‘ i : Fin (2 * n), Îµ i = âˆ‘ i : Fin (2 * n), E Îµ (i : â„•) :=
          Finset.sum_congr rfl (fun i _ => (hE2 Îµ i).symm)
      _ = âˆ‘ m âˆˆ Finset.range (2 * n), E Îµ m := Fin.sum_univ_eq_sum_range (E Îµ) (2 * n)
  have hPper : âˆ€ Îµ : Fin (2 * n) â†’ â„¤, âˆ‘ i, Îµ i = 0 â†’ âˆ€ j, P Îµ (2 * n + j) = P Îµ j := by
    intro Îµ hÎµ j
    rw [hP, hP, Finset.sum_range_add]
    have h2 : âˆ‘ x âˆˆ Finset.range (2 * n), E Îµ x = 0 := by
      rw [â† hsumext Îµ]; exact hÎµ
    rw [h2, zero_add]
    exact Finset.sum_congr rfl (fun x _ => hE1 Îµ x)
  have hProt : âˆ€ (Îµ : Fin (2 * n) â†’ â„¤) (k j : â„•), P (R k Îµ) j = P Îµ (k + j) - P Îµ k := by
    intro Îµ k j
    simp only [hP]
    rw [Finset.sum_range_add]
    have h : âˆ‘ x âˆˆ Finset.range j, E (R k Îµ) x = âˆ‘ x âˆˆ Finset.range j, E Îµ (k + x) :=
      Finset.sum_congr rfl (fun x _ => by rw [hE3, Nat.add_comm x k])
    rw [h]; ring
  have hpath : âˆ€ (Îµ : Fin (2 * n) â†’ â„¤) (j : â„•), j â‰¤ 2 * n â†’ path n Îµ j = P Îµ j := by
    intro Îµ j hj
    rw [hP]
    calc path n Îµ j = âˆ‘ i : Fin (2 * n), if (i : â„•) < j then Îµ i else 0 := by
          simp only [path, Finset.sum_filter]
      _ = âˆ‘ i : Fin (2 * n), (fun m : â„• => if m < j then E Îµ m else 0) (i : â„•) :=
          Finset.sum_congr rfl (fun i _ => by simp only [hE2 Îµ i])
      _ = âˆ‘ m âˆˆ Finset.range (2 * n), if m < j then E Îµ m else 0 :=
          Fin.sum_univ_eq_sum_range (fun m : â„• => if m < j then E Îµ m else 0) (2 * n)
      _ = âˆ‘ m âˆˆ Finset.range j, E Îµ m := by
          have h : Finset.range j = (Finset.range (2 * n)).filter (fun m => m < j) := by
            ext m
            simp only [Finset.mem_range, Finset.mem_filter]
            omega
          rw [h, Finset.sum_filter]
  have hden : âˆ€ Îµ : Fin (2 * n) â†’ â„¤,
      1 + âˆ‘ j âˆˆ Finset.Icc 1 (2 * n - 1), (3 : â„) ^ (path n Îµ j) = Q Îµ := by
    intro Îµ
    rw [hQ]
    have h0 : P Îµ 0 = 0 := by rw [hP]; simp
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
    rw [hpath Îµ j (by omega)]
  have hQpos : âˆ€ Îµ : Fin (2 * n) â†’ â„¤, 0 < Q Îµ := by
    intro Îµ
    rw [hQ]
    exact Finset.sum_pos (fun j _ => by positivity) âŸ¨0, Finset.mem_range.mpr hNâŸ©
  have hQrot : âˆ€ Îµ : Fin (2 * n) â†’ â„¤, âˆ‘ i, Îµ i = 0 â†’ âˆ€ k : â„•,
      Q (R k Îµ) = Q Îµ / (3 : â„) ^ (P Îµ k) := by
    intro Îµ hÎµ k
    have hper : âˆ€ j, (3 : â„) ^ (P Îµ (2 * n + j)) = (3 : â„) ^ (P Îµ j) :=
      fun j => by rw [hPper Îµ hÎµ j]
    have hs : âˆ‘ j âˆˆ Finset.range (2 * n), (3 : â„) ^ (P Îµ (j + k))
        = âˆ‘ j âˆˆ Finset.range (2 * n), (3 : â„) ^ (P Îµ j) :=
      hshift â„ (fun m : â„• => (3 : â„) ^ (P Îµ m)) hper k
    rw [hQ, hQ, â† hs, Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hProt, zpow_subâ‚€ (by norm_num : (3 : â„) â‰  0), Nat.add_comm k j]
  have hmem : âˆ€ Îµ âˆˆ S n, âˆ€ k : â„•, R k Îµ âˆˆ S n := by
    intro Îµ hÎµ k
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset] at hÎµ âŠ¢
    obtain âŸ¨h1, h2âŸ© := hÎµ
    refine âŸ¨fun i => ?_, ?_âŸ©
    Â· rw [hR]; exact h1 _
    Â· have h3 : âˆ‘ i, R k Îµ i = âˆ‘ i, Îµ i := by
        rw [hsumext (R k Îµ), hsumext Îµ]
        exact (Finset.sum_congr rfl (fun m _ => hE3 k Îµ m)).trans (hshift â„¤ (E Îµ) (hE1 Îµ) k)
      rw [h3]; exact h2
  have hperm : âˆ€ (g : (Fin (2 * n) â†’ â„¤) â†’ â„) (k : â„•), k â‰¤ 2 * n â†’
      âˆ‘ Îµ âˆˆ S n, g (R k Îµ) = âˆ‘ Îµ âˆˆ S n, g Îµ := by
    intro g k hk
    refine Finset.sum_nbij' (R k) (R (2 * n - k)) ?_ ?_ ?_ ?_ ?_
    Â· intro Îµ hÎµ; exact hmem Îµ hÎµ k
    Â· intro Îµ hÎµ; exact hmem Îµ hÎµ _
    Â· intro Îµ _; rw [hRR, show k + (2 * n - k) = 2 * n by omega, hRN]
    Â· intro Îµ _; rw [hRR, show 2 * n - k + k = 2 * n by omega, hRN]
    Â· intro Îµ _; rfl
  have key1 : âˆ€ Îµ âˆˆ S n, âˆ‘ k âˆˆ Finset.range (2 * n), 1 / Q (R k Îµ) = 1 := by
    intro Îµ hÎµ
    have hs := hsum0 Îµ hÎµ
    have h : âˆ€ k âˆˆ Finset.range (2 * n), 1 / Q (R k Îµ) = (3 : â„) ^ (P Îµ k) / Q Îµ := by
      intro k _
      rw [hQrot Îµ hs k, one_div_div]
    rw [Finset.sum_congr rfl h, â† Finset.sum_div, â† hQ Îµ, div_self (hQpos Îµ).ne']
  have hmain : âˆ‘ k âˆˆ Finset.range (2 * n), âˆ‘ Îµ âˆˆ S n, 1 / Q (R k Îµ) = ((S n).card : â„) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl key1]
    simp
  have hk : âˆ€ k âˆˆ Finset.range (2 * n),
      âˆ‘ Îµ âˆˆ S n, 1 / Q (R k Îµ) = âˆ‘ Îµ âˆˆ S n, 1 / Q Îµ := by
    intro k hk
    exact hperm (fun Îµ => 1 / Q Îµ) k (by have := Finset.mem_range.mp hk; omega)
  rw [Finset.sum_congr rfl hk] at hmain
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hmain
  have hfinal : âˆ‘ Îµ âˆˆ S n, (1 : â„) / (1 + âˆ‘ j âˆˆ Finset.Icc 1 (2 * n - 1), (3 : â„) ^ (path n Îµ j))
      = âˆ‘ Îµ âˆˆ S n, 1 / Q Îµ :=
    Finset.sum_congr rfl (fun Îµ _ => by rw [hden Îµ])
  have hn' : (0 : â„) < n := by exact_mod_cast hn
  have hne : (2 * (n : â„)) â‰  0 := by
    have : (0 : â„) < 2 * (n : â„) := by linarith
    exact this.ne'
  rw [hfinal, eq_div_iff hne]
  push_cast at hmain
  linarith

theorem putnam_2020_b4
    (V : â„• â†’ Set (â„• â†’ â„¤))
    (q : â„• â†’ (â„• â†’ â„¤) â†’ â„)
    (M : â„• â†’ â„)
    (hV : V = fun n â†¦ ({s : â„• â†’ â„¤ | s 0 = 0 âˆ§ (âˆ€ j â‰¥ 2 * n, s j = 0) âˆ§ (âˆ€ j âˆˆ Icc 1 (2 * n), |s j - s (j - 1)| = 1)}))
    (hq : q = fun n s â†¦ 1 + âˆ‘ j âˆˆ Finset.Icc 1 (2 * n - 1), 3 ^ (s j))
    (hM : M = fun n â†¦ (âˆ‘' v : V n, 1 / (q n v)) / (V n).ncard)
    : (M 2020 = putnam_2020_b4_solution) := by
  subst hV hq hM
  have h1 := V_sum 2020
    (fun v : â„• â†’ â„¤ => (1 : â„) / (1 + âˆ‘ j âˆˆ Finset.Icc 1 (2 * 2020 - 1), (3 : â„) ^ (v j)))
  have h2 := V_card 2020
  have h3 := key_identity 2020 (by norm_num)
  have h4 : ((S 2020).card : â„) â‰  0 := by
    have := S_card_pos 2020
    exact_mod_cast this.ne'
  beta_reduce at h1 âŠ¢
  rw [h1, h2, h3]
  unfold putnam_2020_b4_solution
  rw [div_div, div_eq_div_iff (mul_ne_zero (by norm_num) h4) (by norm_num)]
  push_cast
  ring

#print axioms putnam_2020_b4
