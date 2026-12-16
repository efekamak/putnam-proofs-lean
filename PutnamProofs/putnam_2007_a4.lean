import Mathlib

open Set Nat

-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2007_a4_solution : Set (Polynomial â„) := {f : Polynomial â„ | âˆƒ d : â„•, âˆƒ c â‰¥ (1 : â„¤) - d, âˆ€ n : â„, f.eval n = (1 / 9) * ((10 ^ c) * (9 * n + 1) ^ d - 1)}
/--
A \emph{repunit} is a positive integer whose digits in base 10 are all ones. Find all polynomials $f$ with real coefficients such that if $n$ is a repunit, then so is $f(n)$.
-/
lemma repunit_iff (x : â„) :
    (x > 0 âˆ§ x = (Nat.floor x : â„) âˆ§ âˆ€ d âˆˆ Nat.digits 10 (Nat.floor x), d = 1) â†”
      âˆƒ k : â„•, 1 â‰¤ k âˆ§ x = ((10 : â„) ^ k - 1) / 9 := by
  have key : âˆ€ L : List â„•, (âˆ€ d âˆˆ L, d = 1) â†’ Nat.ofDigits 10 L * 9 + 1 = 10 ^ L.length := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a L ih =>
      intro h
      have ha : a = 1 := h a (by simp)
      have := ih (fun d hd => h d (by simp [hd]))
      rw [Nat.ofDigits_cons, List.length_cons, pow_succ, ha]
      omega
  constructor
  Â· rintro âŸ¨hx, hfl, hdâŸ©
    have hm := key _ hd
    rw [Nat.ofDigits_digits] at hm
    refine âŸ¨(Nat.digits 10 (Nat.floor x)).length, ?_, ?_âŸ©
    Â· by_contra hlt
      have h0 : (Nat.digits 10 (Nat.floor x)).length = 0 := by omega
      rw [h0, pow_zero] at hm
      have : Nat.floor x = 0 := by omega
      rw [this, Nat.cast_zero] at hfl
      linarith
    Â· have : ((Nat.floor x : â„•) : â„) * 9 + 1 = 10 ^ (Nat.digits 10 (Nat.floor x)).length := by
        exact_mod_cast hm
      rw [â† hfl] at this
      linarith
  Â· rintro âŸ¨k, hk, rflâŸ©
    have hr := key (List.replicate k 1) (fun d hd => (List.mem_replicate.mp hd).2)
    rw [List.length_replicate] at hr
    obtain âŸ¨r, hrdefâŸ© : âˆƒ r, r = Nat.ofDigits 10 (List.replicate k 1) := âŸ¨_, rflâŸ©
    rw [â† hrdef] at hr
    have hcast : ((10:â„)^k - 1)/9 = (r:â„) := by
      have : (r:â„)*9+1 = 10^k := by exact_mod_cast hr
      linarith
    have hdig : Nat.digits 10 r = List.replicate k 1 := by
      rw [hrdef]
      apply Nat.digits_ofDigits 10 (by norm_num)
      Â· intro l hl
        rw [(List.mem_replicate.mp hl).2]
        norm_num
      Â· intro h
        rw [(List.mem_replicate.mp (List.getLast_mem h)).2]
        norm_num
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      Â· rw [h] at hr
        have := Nat.pow_le_pow_right (by norm_num : 0 < 10) hk
        rw [pow_one] at this
        omega
      Â· exact h
    rw [hcast, Nat.floor_natCast]
    refine âŸ¨?_, rfl, ?_âŸ©
    Â· exact_mod_cast hr0
    Â· rw [hdig]
      intro d hd
      exact (List.mem_replicate.mp hd).2

lemma sol_forward (f : Polynomial â„) (hf : f âˆˆ putnam_2007_a4_solution)
    (k : â„•) (hk : 1 â‰¤ k) :
    âˆƒ j : â„•, 1 â‰¤ j âˆ§ f.eval (((10 : â„) ^ k - 1) / 9) = ((10 : â„) ^ j - 1) / 9 := by
  obtain âŸ¨d, c, hc, hâŸ© := hf
  have hkd : (0:â„¤) â‰¤ ((k:â„¤) - 1) * (d:â„¤) := by
    apply mul_nonneg
    Â· have : (1:â„¤) â‰¤ k := by exact_mod_cast hk
      linarith
    Â· exact_mod_cast Nat.zero_le d
  have hj : (1:â„¤) â‰¤ c + ((k*d : â„•) : â„¤) := by
    push_cast
    nlinarith
  obtain âŸ¨j, hjeqâŸ© : âˆƒ j : â„•, (j:â„¤) = c + ((k*d : â„•) : â„¤) :=
    âŸ¨(c + ((k*d : â„•) : â„¤)).toNat, Int.toNat_of_nonneg (by linarith)âŸ©
  refine âŸ¨j, by omega, ?_âŸ©
  have e : (10:â„)^j = 10^c * ((10:â„)^k)^d := by
    calc (10:â„)^j = (10:â„)^((j:â„¤)) := (zpow_natCast _ _).symm
      _ = 10^c * ((10:â„)^k)^d := by
        rw [hjeq, zpow_addâ‚€ (by norm_num), zpow_natCast, pow_mul]
  rw [h]
  have h9 : 9 * (((10:â„) ^ k - 1) / 9) + 1 = 10 ^ k := by ring
  rw [h9, e]
  ring

lemma backward_reduce (f : Polynomial â„)
    (hf : âˆ€ k : â„•, 1 â‰¤ k â†’ âˆƒ j : â„•, 1 â‰¤ j âˆ§
      f.eval (((10 : â„) ^ k - 1) / 9) = ((10 : â„) ^ j - 1) / 9) :
    âˆƒ g : Polynomial â„,
      (âˆ€ k : â„•, 1 â‰¤ k â†’ âˆƒ j : â„•, 1 â‰¤ j âˆ§ g.eval ((10 : â„) ^ k) = (10 : â„) ^ j) âˆ§
      âˆ€ n : â„, f.eval n = (g.eval (9 * n + 1) - 1) / 9 := by
  refine âŸ¨Polynomial.C 9 * f.comp (Polynomial.C (1/9) * (Polynomial.X - Polynomial.C 1)) + Polynomial.C 1, ?_, ?_âŸ©
  Â· intro k hk
    obtain âŸ¨j, hj, hâŸ© := hf k hk
    refine âŸ¨j, hj, ?_âŸ©
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X]
    have : (1/9 : â„) * (10^k - 1) = (10^k-1)/9 := by ring
    rw [this, h]; ring
  Â· intro n
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X]
    have : (1/9:â„) * (9*n+1-1) = n := by ring
    rw [this]; ring

lemma poly_powers (g : Polynomial â„)
    (hg : âˆ€ k : â„•, 1 â‰¤ k â†’ âˆƒ j : â„•, 1 â‰¤ j âˆ§ g.eval ((10 : â„) ^ k) = (10 : â„) ^ j) :
    âˆƒ d : â„•, âˆƒ c : â„¤, (1 : â„¤) - d â‰¤ c âˆ§ âˆ€ y : â„, g.eval y = (10 : â„) ^ c * y ^ d := by
  have key : âˆ€ p q : â„¤, p < q â†’ 10 * (10:â„)^p â‰¤ (10:â„)^q := by
    intro p q hpq
    have := zpow_le_zpow_rightâ‚€ (by norm_num : (1:â„) â‰¤ 10) (show p + 1 â‰¤ q by omega)
    rw [zpow_add_oneâ‚€ (by norm_num)] at this
    linarith
  have hg0 : g â‰  0 := by
    intro h
    obtain âŸ¨j, -, hjâŸ© := hg 1 le_rfl
    rw [h] at hj
    simp only [Polynomial.eval_zero] at hj
    have := pow_pos (by norm_num : (0:â„) < 10) j
    linarith
  have ha0 : g.leadingCoeff â‰  0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
  have rep : âˆ€ k : â„•, 1 â‰¤ k â†’ âˆƒ j : â„•, 1 â‰¤ j âˆ§
      g.eval ((10:â„)^k) / ((10:â„)^k)^g.natDegree
        = (10:â„)^((j:â„¤) - ((k*g.natDegree : â„•):â„¤)) := by
    intro k hk
    obtain âŸ¨j, hj1, hjâŸ© := hg k hk
    refine âŸ¨j, hj1, ?_âŸ©
    rw [hj, zpow_subâ‚€ (by norm_num), zpow_natCast, zpow_natCast, pow_mul]
  have hlim : Filter.Tendsto
      (fun k : â„• => g.eval ((10:â„)^k) / ((10:â„)^k)^g.natDegree) Filter.atTop
      (nhds g.leadingCoeff) := by
    have h1 : Filter.Tendsto (fun x : â„ =>
        ((g.eval x) - g.leadingCoeff * x ^ g.natDegree) / (g.leadingCoeff * x ^ g.natDegree))
        Filter.atTop (nhds 0) :=
      (Polynomial.isEquivalent_atTop_lead g).isLittleO.tendsto_div_nhds_zero
    have h3 : Filter.Tendsto (fun x : â„ =>
        g.leadingCoeff * (((g.eval x) - g.leadingCoeff * x ^ g.natDegree) /
          (g.leadingCoeff * x ^ g.natDegree)) + g.leadingCoeff)
        Filter.atTop (nhds (g.leadingCoeff * 0 + g.leadingCoeff)) :=
      (h1.const_mul g.leadingCoeff).add_const g.leadingCoeff
    rw [mul_zero, zero_add] at h3
    have h2 : Filter.Tendsto (fun x : â„ => g.eval x / x ^ g.natDegree) Filter.atTop
        (nhds g.leadingCoeff) := by
      refine h3.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with x hx
      have hx' : x ^ g.natDegree â‰  0 := by positivity
      field_simp
      try ring
    exact h2.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hu_pos : âˆ€ k : â„•, 1 â‰¤ k â†’
      0 < g.eval ((10:â„)^k) / ((10:â„)^k)^g.natDegree := by
    intro k hk
    obtain âŸ¨j, -, hjâŸ© := rep k hk
    rw [hj]; positivity
  generalize g.leadingCoeff = a at hlim ha0
  have ha_pos : 0 < a := by
    have : 0 â‰¤ a := ge_of_tendsto hlim
      (Filter.eventually_atTop.2 âŸ¨1, fun k hk => (hu_pos k hk).leâŸ©)
    exact lt_of_le_of_ne this (Ne.symm ha0)
  have disc : âˆ€ m m' : â„¤, |(10:â„)^m - a| < a/10 â†’ |(10:â„)^m' - a| < a/10 â†’ m = m' := by
    intro m m' h1 h2
    rw [abs_lt] at h1 h2
    rcases lt_trichotomy m m' with h | h | h
    Â· have := key m m' h
      linarith [h1.1, h2.2]
    Â· exact h
    Â· have := key m' m h
      linarith [h1.2, h2.1]
  obtain âŸ¨N, hNâŸ© := Metric.tendsto_atTop.1 hlim (a/10) (div_pos ha_pos (by norm_num))
  have step : âˆ€ k, N+1 â‰¤ k â†’
      g.eval ((10:â„)^k) / ((10:â„)^k)^g.natDegree
        = g.eval ((10:â„)^(k+1)) / ((10:â„)^(k+1))^g.natDegree := by
    intro k hk
    obtain âŸ¨j, -, hjâŸ© := rep k (by omega)
    obtain âŸ¨j', -, hj'âŸ© := rep (k+1) (by omega)
    have h1 : dist (g.eval ((10:â„)^k) / ((10:â„)^k)^g.natDegree) a < a/10 :=
      hN k (by omega)
    have h2 : dist (g.eval ((10:â„)^(k+1)) / ((10:â„)^(k+1))^g.natDegree) a < a/10 :=
      hN (k+1) (by omega)
    rw [hj, Real.dist_eq] at h1
    rw [hj', Real.dist_eq] at h2
    rw [hj, hj', disc _ _ h1 h2]
  have const : âˆ€ n : â„•,
      g.eval ((10:â„)^(N+1+n)) / ((10:â„)^(N+1+n))^g.natDegree
        = g.eval ((10:â„)^(N+1)) / ((10:â„)^(N+1))^g.natDegree := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => exact (step (N+1+n) (by omega)).symm.trans ih
  obtain âŸ¨j0, -, hj0âŸ© := rep (N+1) (by omega)
  obtain âŸ¨c, hcâŸ© : âˆƒ c : â„¤, g.eval ((10:â„)^(N+1)) / ((10:â„)^(N+1))^g.natDegree
      = (10:â„)^c := âŸ¨_, hj0âŸ©
  have hv : âˆ€ n : â„•, g.eval ((10:â„)^(N+1+n))
      = (10:â„)^c * ((10:â„)^(N+1+n))^g.natDegree := by
    intro n
    have h := const n
    rw [hc] at h
    rw [div_eq_iff (by positivity)] at h
    exact h
  have hpoly : g = Polynomial.C ((10:â„)^c) * Polynomial.X ^ g.natDegree := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_of_injective_forall_mem (f := fun n : â„• => (10:â„)^(N+1+n)) ?_ ?_
    Â· intro x y hxy
      have hxy' : (10:â„)^(N+1+x) = 10^(N+1+y) := hxy
      have h : (10:â„•)^(N+1+x) = 10^(N+1+y) := by exact_mod_cast hxy'
      have := Nat.pow_right_injective (by norm_num : 2 â‰¤ 10) h
      omega
    Â· intro n
      simp only [Set.mem_setOf_eq, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact hv n
  have hall : âˆ€ y : â„, g.eval y = (10:â„)^c * y^g.natDegree := by
    intro y
    have := congrArg (Polynomial.eval y) hpoly
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X] at this
    exact this
  refine âŸ¨g.natDegree, c, ?_, hallâŸ©
  by_contra hlt
  push_neg at hlt
  obtain âŸ¨j, hj1, hjâŸ© := hg 1 le_rfl
  have e1 : (10:â„)^(j:â„¤) = (10:â„)^(c + (g.natDegree:â„¤)) := by
    rw [zpow_natCast, â† hj, hall, zpow_addâ‚€ (by norm_num), zpow_natCast]
    simp
  have h3 := key (c + g.natDegree) j (by omega)
  have hp : (0:â„) < (10:â„)^(c + (g.natDegree:â„¤)) := by positivity
  rw [â† e1] at hp
  rw [e1] at h3
  linarith

theorem putnam_2007_a4
    (S : Set (Polynomial â„))
    (repunit : â„ â†’ Prop)
    (hrepunit : âˆ€ x, repunit x â†” x > 0 âˆ§ x = floor x âˆ§ âˆ€ d âˆˆ (digits 10 (floor x)), d = 1)
    (hS : âˆ€ f, f âˆˆ S â†” (âˆ€ n : â„, repunit n â†’ repunit (f.eval n)))
    : (S = putnam_2007_a4_solution) := by
  ext f
  rw [hS]
  constructor
  Â· intro h
    have hf : âˆ€ k : â„•, 1 â‰¤ k â†’ âˆƒ j : â„•, 1 â‰¤ j âˆ§
        f.eval (((10 : â„) ^ k - 1) / 9) = ((10 : â„) ^ j - 1) / 9 := by
      intro k hk
      have hr : repunit (((10 : â„) ^ k - 1) / 9) :=
        (hrepunit _).2 ((repunit_iff _).2 âŸ¨k, hk, rflâŸ©)
      have h2 := (hrepunit _).1 (h _ hr)
      obtain âŸ¨j, hj, hj'âŸ© := (repunit_iff _).1 h2
      exact âŸ¨j, hj, hj'âŸ©
    obtain âŸ¨g, hg, hfgâŸ© := backward_reduce f hf
    obtain âŸ¨d, c, hc, hgcâŸ© := poly_powers g hg
    refine âŸ¨d, c, hc, fun n => ?_âŸ©
    rw [hfg n, hgc]
    ring
  Â· intro h n hn
    obtain âŸ¨k, hk, rflâŸ© := (repunit_iff n).1 ((hrepunit n).1 hn)
    obtain âŸ¨j, hj, hj'âŸ© := sol_forward f h k hk
    rw [hrepunit, repunit_iff]
    exact âŸ¨j, hj, hj'âŸ©

#print axioms putnam_2007_a4
