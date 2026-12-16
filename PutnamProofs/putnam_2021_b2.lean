import Mathlib

open Filter Topology

-- The answer below is PutnamBench's reference answer, given to the prover.
noncomputable abbrev putnam_2021_b2_solution : â„ := 2 / 3
/--
Determine the maximum value of the sum $S = \sum_{n=1}^\infty \frac{n}{2^n}(a_1a_2 \dots a_n)^{1/n}$ over all sequences $a_1,a_2,a_3,\dots$ of nonnegative real numbers satisfying $\sum_{k=1}^\infty a_k=1$.
-/
-- Pointwise AM-GM bound (weights `4^k`, using `âˆ_{kâ‰¤n} 4^k = 2^{n(n+1)}`).
lemma b2_amgm (a : â„•+ â†’ â„) (h0 : âˆ€ k, 0 â‰¤ a k) (n : â„•+) :
    (n / 2 ^ (n : â„•) * (âˆ k âˆˆ Finset.Icc 1 n, a k) ^ (1 / n : â„) : â„) â‰¤
      âˆ‘ k âˆˆ Finset.Icc 1 n, (4 : â„) ^ (k : â„•) * a k / 2 ^ (2 * (n : â„•) + 1) := by
  have hn0 : (n : â„•) â‰  0 := n.pos.ne'
  have hnpos : (0 : â„) < ((n : â„•) : â„) := by exact_mod_cast n.pos
  have hcard : (Finset.Icc 1 n).card = (n : â„•) := by
    rw [PNat.card_Icc]; simp
  have hsum0 : âˆ€ m : â„•, (âˆ‘ i âˆˆ Finset.Icc 1 m, i) * 2 = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]; ring
  have hsum : âˆ‘ k âˆˆ Finset.Icc 1 n, (k : â„•) = âˆ‘ i âˆˆ Finset.Icc 1 (n : â„•), i := by
    refine Finset.sum_bij (fun k _ => (k : â„•)) ?_ ?_ ?_ ?_
    Â· intro k hk
      rw [Finset.mem_Icc] at hk âŠ¢
      exact âŸ¨k.pos, hk.2âŸ©
    Â· intro k _ l _ h
      exact PNat.coe_injective h
    Â· intro b hb
      obtain âŸ¨hb1, hb2âŸ© := Finset.mem_Icc.mp hb
      have hb0 : 0 < b := by omega
      exact âŸ¨âŸ¨b, hb0âŸ©, Finset.mem_Icc.mpr âŸ¨PNat.one_le _, (PNat.coe_le_coe _ _).mp hb2âŸ©, rflâŸ©
    Â· intro k _; rfl
  have h2 : 2 * âˆ‘ i âˆˆ Finset.Icc 1 (n : â„•), i = ((n : â„•) + 1) * (n : â„•) := by
    rw [mul_comm 2, hsum0]; ring
  have hprod : âˆ k âˆˆ Finset.Icc 1 n, (4 : â„) ^ (k : â„•) = (2 ^ ((n : â„•) + 1)) ^ (n : â„•) := by
    rw [Finset.prod_pow_eq_pow_sum, hsum, show (4 : â„) = 2 ^ 2 by norm_num,
      â† pow_mul (2 : â„) 2, h2, pow_mul]
  have hP : 0 â‰¤ âˆ k âˆˆ Finset.Icc 1 n, a k := Finset.prod_nonneg fun k _ => h0 k
  have hz : âˆ€ k âˆˆ Finset.Icc 1 n, 0 â‰¤ (4 : â„) ^ (k : â„•) * a k :=
    fun k _ => mul_nonneg (by positivity) (h0 k)
  have hpr : âˆ€ (s : Finset â„•+) (f : â„•+ â†’ â„) (r : â„), (âˆ€ i âˆˆ s, 0 â‰¤ f i) â†’
      âˆ i âˆˆ s, f i ^ r = (âˆ i âˆˆ s, f i) ^ r := by
    intro s f r
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert x s hx ih =>
      intro h
      rw [Finset.prod_insert hx, Finset.prod_insert hx,
        ih (fun i hi => h i (Finset.mem_insert_of_mem hi)),
        Real.mul_rpow (h x (Finset.mem_insert_self _ _))
          (Finset.prod_nonneg fun i hi => h i (Finset.mem_insert_of_mem hi))]
  have am : âˆ k âˆˆ Finset.Icc 1 n, ((4 : â„) ^ (k : â„•) * a k) ^ (1 / ((n : â„•) : â„))
      â‰¤ âˆ‘ k âˆˆ Finset.Icc 1 n, 1 / ((n : â„•) : â„) * ((4 : â„) ^ (k : â„•) * a k) :=
    Real.geom_mean_le_arith_mean_weighted (Finset.Icc 1 n)
      (fun _ => 1 / ((n : â„•) : â„)) (fun k => (4 : â„) ^ (k : â„•) * a k)
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, hcard, nsmul_eq_mul]; field_simp) hz
  rw [hpr _ _ _ hz, Finset.prod_mul_distrib, hprod,
    Real.mul_rpow (by positivity) hP, one_div ((n : â„•) : â„),
    Real.pow_rpow_inv_natCast (by positivity) hn0, â† Finset.mul_sum] at am
  show ((n : â„•) : â„) / 2 ^ (n : â„•) * (âˆ k âˆˆ Finset.Icc 1 n, a k) ^ (1 / ((n : â„•) : â„)) â‰¤ _
  rw [one_div ((n : â„•) : â„), â† Finset.sum_div]
  generalize (âˆ k âˆˆ Finset.Icc 1 n, a k) ^ (((n : â„•) : â„))â»Â¹ = P at am âŠ¢
  generalize âˆ‘ k âˆˆ Finset.Icc 1 n, (4 : â„) ^ (k : â„•) * a k = S at am âŠ¢
  have key : ((n : â„•) : â„) * (2 ^ ((n : â„•) + 1) * P) â‰¤ S := by
    have := mul_le_mul_of_nonneg_left am hnpos.le
    rwa [mul_inv_cancel_leftâ‚€ hnpos.ne'] at this
  have e : ((n : â„•) : â„) / 2 ^ (n : â„•) * P
      = ((n : â„•) : â„) * (2 ^ ((n : â„•) + 1) * P) / 2 ^ (2 * (n : â„•) + 1) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity),
      show 2 * (n : â„•) + 1 = (n : â„•) + ((n : â„•) + 1) by ring,
      pow_add (2 : â„) (n : â„•) ((n : â„•) + 1)]
    ring
  rw [e]
  exact div_le_div_of_nonneg_right key (by positivity)
lemma b2_bound_hasSum (a : â„•+ â†’ â„) (h0 : âˆ€ k, 0 â‰¤ a k) (hs : Summable a)
    (h1 : âˆ‘' k, a k = 1) :
    HasSum (fun n : â„•+ =>
      âˆ‘ k âˆˆ Finset.Icc 1 n, (4 : â„) ^ (k : â„•) * a k / 2 ^ (2 * (n : â„•) + 1)) (2 / 3) := by
  let g : â„•+ Ã— â„•+ â†’ â„ := fun p =>
    if p.1 â‰¤ p.2 then (4 : â„) ^ (p.1 : â„•) * a p.1 / 2 ^ (2 * (p.2 : â„•) + 1) else 0
  have hg0 : âˆ€ p, 0 â‰¤ g p := by
    intro p
    simp only [g]
    split_ifs
    Â· have := h0 p.1
      positivity
    Â· exact le_rfl
  have hin : âˆ€ k : â„•+, HasSum (fun n => g (k, n)) (2 / 3 * a k) := by
    intro k
    let i : â„• â†’ â„•+ := fun m => âŸ¨(k : â„•) + m, Nat.add_pos_left k.pos mâŸ©
    have hi : Function.Injective i := by
      intro x y h
      have := congrArg (fun z : â„•+ => (z : â„•)) h
      simpa [i] using this
    refine (hi.hasSum_iff ?_).mp ?_
    Â· intro n hn
      simp only [g]
      rw [if_neg]
      intro hkn
      apply hn
      have : (k : â„•) â‰¤ (n : â„•) := hkn
      refine âŸ¨(n : â„•) - k, ?_âŸ©
      apply PNat.eq
      show (k : â„•) + ((n : â„•) - k) = n
      omega
    Â· have e : (fun n => g (k, n)) âˆ˜ i = fun m : â„• => a k / 2 * (1 / 4 : â„) ^ m := by
        funext m
        have hle : k â‰¤ i m := by
          show (k : â„•) â‰¤ (k : â„•) + m
          omega
        simp only [Function.comp, g, if_pos hle]
        have hc : ((i m : â„•+) : â„•) = (k : â„•) + m := rfl
        have h2 : (2:â„)^(2*((k:â„•)+m)+1) = 4^(k:â„•) * 4^m * 2 := by
          rw [pow_succ, pow_mul, â† pow_add]
          norm_num
        rw [hc, h2, div_pow, one_pow, mul_assoc, mul_div_mul_left _ _ (by positivity)]
        ring
      rw [e]
      have := (hasSum_geometric_of_lt_one (r := (1/4 : â„)) (by norm_num) (by norm_num)).mul_left (a k / 2)
      have hv : 2 / 3 * a k = a k / 2 * (1 - 1/4 : â„)â»Â¹ := by
        rw [show (1 - 1/4 : â„)â»Â¹ = 4/3 by norm_num]
        ring
      rw [hv]
      exact this
  have hsg : Summable g := by
    rw [summable_prod_of_nonneg hg0]
    exact âŸ¨fun k => (hin k).summable,
      (hs.mul_left (2/3)).congr fun k => ((hin k).tsum_eq).symmâŸ©
  have hG : HasSum g (2 / 3) := by
    have := hsg.hasSum.prod_fiberwise hin
    have e : âˆ‘' p, g p = 2 / 3 := by
      rw [â† this.tsum_eq, tsum_mul_left, h1, mul_one]
    rw [â† e]; exact hsg.hasSum
  have hG' : HasSum (g âˆ˜ (Equiv.prodComm â„•+ â„•+)) (2 / 3) :=
    (Equiv.prodComm â„•+ â„•+).hasSum_iff.mpr hG
  refine hG'.prod_fiberwise (fun n => ?_)
  show HasSum (fun k => g (k, n)) _
  have : âˆ‘ k âˆˆ Finset.Icc 1 n, (4 : â„) ^ (k : â„•) * a k / 2 ^ (2 * (n : â„•) + 1)
      = âˆ‘ k âˆˆ Finset.Icc 1 n, g (k, n) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [g, if_pos (Finset.mem_Icc.mp hk).2]
  rw [this]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  have : Â¬ k â‰¤ n := fun h => hk (Finset.mem_Icc.mpr âŸ¨PNat.one_le k, hâŸ©)
  simp [g, this]
lemma b2_ex_hasSum_one : HasSum (fun k : â„•+ => (3 / 4 ^ (k : â„•) : â„)) 1 := by
  rw [â† Equiv.pnatEquivNat.symm.hasSum_iff]
  have h : ((fun k : â„•+ => (3 / 4 ^ (k : â„•) : â„)) âˆ˜ Equiv.pnatEquivNat.symm)
      = fun n : â„• => 3/4 * (1/4 : â„)^n := by
    funext n
    have hc : ((Equiv.pnatEquivNat.symm n : â„•+) : â„•) = n + 1 := rfl
    show (3 : â„) / 4 ^ ((Equiv.pnatEquivNat.symm n : â„•+) : â„•) = _
    rw [hc, pow_succ, div_pow, one_pow]
    ring
  rw [h]
  have := (hasSum_geometric_of_lt_one (r := (1/4 : â„)) (by norm_num) (by norm_num)).mul_left (3/4)
  have e1 : (3/4 : â„) * (1 - 1/4)â»Â¹ = 1 := by norm_num
  rwa [e1] at this
lemma b2_ex_prod (n : â„•+) :
    (âˆ k âˆˆ Finset.Icc 1 n, (3 / 4 ^ (k : â„•) : â„)) ^ (1 / n : â„) = 3 / 2 ^ ((n : â„•) + 1) := by
  have key : âˆ€ m : â„•, âˆ k âˆˆ Finset.Icc 1 m, (3 / 4 ^ k : â„) = (3 / 2 ^ (m + 1)) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 â‰¤ m + 1), ih]
      rw [div_pow, div_pow, div_mul_div_comm, â† pow_succ,
        show (4:â„) = 2 ^ 2 by norm_num, â† pow_mul, â† pow_mul, â† pow_mul, â† pow_add]
      have e : (m + 1) * m + 2 * (m + 1) = (m + 1 + 1) * (m + 1) := by ring
      rw [e]
  have h : âˆ k âˆˆ Finset.Icc 1 n, (3 / 4 ^ (k : â„•) : â„)
      = âˆ k âˆˆ Finset.Icc 1 (n : â„•), (3 / 4 ^ k : â„) := by
    refine Finset.prod_nbij (fun k : â„•+ => (k : â„•)) ?_ ?_ ?_ ?_
    Â· intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk âŠ¢
      exact âŸ¨k.pos, by exact_mod_cast hk.2âŸ©
    Â· intro x _ y _ hxy
      exact PNat.coe_injective hxy
    Â· intro m hm
      simp only [Finset.coe_Icc, Set.mem_Icc, Set.mem_image] at hm âŠ¢
      have hpos : 0 < m := by omega
      exact âŸ¨âŸ¨m, hposâŸ©, âŸ¨PNat.one_le _, (PNat.coe_le_coe _ _).1 hm.2âŸ©, rflâŸ©
    Â· intro k _
      rfl
  rw [h, key, one_div]
  exact Real.pow_rpow_inv_natCast (by positivity) n.ne_zero
lemma b2_ex_series :
    HasSum (fun n : â„•+ => (n / 2 ^ (n : â„•) * (3 / 2 ^ ((n : â„•) + 1)) : â„)) (2 / 3) := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1/4 : â„)) (by norm_num)).mul_left (3/2)
  have e : (3/2 : â„) * ((1/4) / (1 - 1/4)^2) = 2/3 := by norm_num
  rw [e] at h
  have h2 : HasSum ((fun n : â„• => (3/2 : â„) * (n * (1/4)^n)) âˆ˜ ((â†‘) : â„•+ â†’ â„•)) (2/3) := by
    rw [PNat.coe_injective.hasSum_iff]
    Â· exact h
    Â· intro x hx
      have : x = 0 := by
        by_contra hne
        exact hx âŸ¨âŸ¨x, Nat.pos_of_ne_zero hneâŸ©, rflâŸ©
      subst this
      simp
  refine h2.congr_fun (fun n => ?_)
  simp only [Function.comp]
  have h4 : (4:â„)^(n:â„•) = 2^(n:â„•) * 2^(n:â„•) := by
    rw [â† mul_pow]; norm_num
  rw [pow_succ, div_pow, one_pow, h4]
  field_simp
  try ring

theorem putnam_2021_b2 :
    IsGreatest
      {S | âˆƒ a : â„•+ â†’ â„, (âˆ‘' k, a k = 1) âˆ§ (âˆ€ k, 0 â‰¤ a k) âˆ§
        S = âˆ‘' n : â„•+, n / 2 ^ (n : â„•) * (âˆ k âˆˆ Finset.Icc 1 n, a k) ^ (1 / n : â„)}
      putnam_2021_b2_solution := by
  rw [show putnam_2021_b2_solution = (2 / 3 : â„) from rfl]
  constructor
  Â· refine âŸ¨fun k => (3 / 4 ^ (k : â„•) : â„), b2_ex_hasSum_one.tsum_eq, ?_, ?_âŸ©
    Â· intro k; positivity
    Â· have h : HasSum (fun n : â„•+ =>
          (n / 2 ^ (n : â„•) * (âˆ k âˆˆ Finset.Icc 1 n, (3 / 4 ^ (k : â„•) : â„)) ^ (1 / n : â„) : â„))
          (2 / 3) := by
        convert b2_ex_series using 1
        funext n
        rw [b2_ex_prod]
      exact h.tsum_eq.symm
  Â· rintro S âŸ¨a, h1, h0, rflâŸ©
    have hs : Summable a := by
      by_contra hns
      rw [tsum_eq_zero_of_not_summable hns] at h1
      norm_num at h1
    have hb := b2_bound_hasSum a h0 hs h1
    have hnn : âˆ€ n : â„•+, (0 : â„) â‰¤
        n / 2 ^ (n : â„•) * (âˆ k âˆˆ Finset.Icc 1 n, a k) ^ (1 / n : â„) := by
      intro n
      apply mul_nonneg (by positivity)
      exact Real.rpow_nonneg (Finset.prod_nonneg fun k _ => h0 k) _
    have hsum : Summable (fun n : â„•+ =>
        (n / 2 ^ (n : â„•) * (âˆ k âˆˆ Finset.Icc 1 n, a k) ^ (1 / n : â„) : â„)) :=
      Summable.of_nonneg_of_le hnn (b2_amgm a h0) hb.summable
    exact hasSum_le (b2_amgm a h0) hsum.hasSum hb

#print axioms putnam_2021_b2
