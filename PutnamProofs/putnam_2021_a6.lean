import Mathlib

open Filter Topology

-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2021_a6_solution : Prop := True
/--
Let $P(x)$ be a polynomial whose coefficients are all either $0$ or $1$. Suppose that $P(x)$ can be written as a product of two nonconstant polynomials with integer coefficients. Does it follow that $P(2)$ is a composite integer?
-/
-- Odlyzkoâ€“Poonen: complex roots of a nonzero 0/1 polynomial have real part < 3/2.
lemma root_re_lt (P : Polynomial â„¤) (hP : âˆ€ n : â„•, P.coeff n = 0 âˆ¨ P.coeff n = 1)
    (hne : P â‰  0) (z : â„‚) (hz : Polynomial.aeval z P = 0) : z.re < 3 / 2 := by
  have key : âˆ€ (w : â„‚), â€–wâ€–^2 â‰¤ 2/3 * w.re â†’ âˆ€ (c : â„• â†’ â„), (âˆ€ m, 0 â‰¤ c m) â†’
      (âˆ€ m, c m â‰¤ 1) â†’ âˆ€ N : â„•,
      0 < 1 + âˆ‘ m âˆˆ Finset.range N, c m * (w^(m+1)).re := by
    intro w h c hc0 hc1 N
    have hÏ0 : 0 â‰¤ â€–wâ€– := norm_nonneg _
    have hxle : w.re â‰¤ â€–wâ€– := (le_abs_self _).trans (Complex.abs_re_le_norm w)
    have hxnn : 0 â‰¤ w.re := by nlinarith [sq_nonneg â€–wâ€–]
    have hÏ23 : â€–wâ€– â‰¤ 2/3 := by
      by_contra hh
      push_neg at hh
      nlinarith [mul_pos (sub_pos.2 hh) (by linarith : (0:â„) < â€–wâ€–)]
    have hb : âˆ€ (k m : â„•), -â€–wâ€–^k â‰¤ c m * (w^k).re := by
      intro k m
      have h1 : -â€–wâ€–^k â‰¤ (w^k).re := by
        have := Complex.abs_re_le_norm (w^k)
        rw [norm_pow] at this
        linarith [neg_abs_le ((w^k).re)]
      have h2 : 0 â‰¤ â€–wâ€–^k := by positivity
      nlinarith [mul_nonneg (hc0 m) (by linarith : 0 â‰¤ (w^k).re + â€–wâ€–^k),
        mul_nonneg (sub_nonneg.2 (hc1 m)) h2]
    have hG : âˆ€ n : â„•, âˆ‘ m âˆˆ Finset.range n, â€–wâ€–^m â‰¤ 3 := by
      intro n
      have h1 : âˆ€ n : â„•, (1 - â€–wâ€–) * âˆ‘ m âˆˆ Finset.range n, â€–wâ€–^m = 1 - â€–wâ€–^n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
      have h1n := h1 n
      have hp : 0 â‰¤ â€–wâ€–^n := by positivity
      have hs : 0 â‰¤ âˆ‘ m âˆˆ Finset.range n, â€–wâ€–^m :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      nlinarith [mul_nonneg (by linarith : (0:â„) â‰¤ 1 - â€–wâ€– - 1/3) hs]
    have hsum : âˆ€ N' : â„•, âˆ‘ m âˆˆ Finset.range (N'+2), c m * (w^(m+1)).re
        = âˆ‘ m âˆˆ Finset.range N', c (m+2) * (w^(m+2+1)).re + c 1 * (w^2).re + c 0 * w.re := by
      intro N'
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] <;> simp only [zero_add, pow_one] <;> rfl
    have hw2 : (w^2).re = w.re^2 - w.im^2 := by
      rw [pow_two, Complex.mul_re]; ring
    have hnorm : â€–wâ€–^2 = w.re^2 + w.im^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hÏ2 : â€–wâ€–^2 â‰¤ 4/9 := by nlinarith
    have hÏ3 : â€–wâ€–^3 â‰¤ 2/3 * â€–wâ€–^2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hÏ23) (sq_nonneg â€–wâ€–)]
    have hÏ3' : 0 â‰¤ â€–wâ€–^3 := by positivity
    by_cases hN : N < 2
    Â· interval_cases N
      Â· simp
      Â· rw [Finset.sum_range_one]
        have e : (w^(0+1)).re = w.re := by simp
        rw [e]
        nlinarith [mul_nonneg (hc0 0) hxnn]
    Â· push_neg at hN
      obtain âŸ¨N', rflâŸ© := Nat.exists_eq_add_of_le' hN
      have e := hsum N'
      have htail : âˆ‘ m âˆˆ Finset.range N', -(â€–wâ€–^3 * â€–wâ€–^m)
          â‰¤ âˆ‘ m âˆˆ Finset.range N', c (m+2) * (w^(m+2+1)).re :=
        Finset.sum_le_sum (fun m _ => by
          have h1 := hb (m+2+1) (m+2)
          have e2 : â€–wâ€–^(m+2+1) = â€–wâ€–^3 * â€–wâ€–^m := by ring
          linarith)
      have hneg : âˆ‘ m âˆˆ Finset.range N', -(â€–wâ€–^3 * â€–wâ€–^m)
          = -(â€–wâ€–^3 * âˆ‘ m âˆˆ Finset.range N', â€–wâ€–^m) := by
        rw [Finset.sum_neg_distrib, â† Finset.mul_sum]
      have hGN := hG N'
      have hT : -(3 * â€–wâ€–^3) â‰¤ âˆ‘ m âˆˆ Finset.range N', c (m+2) * (w^(m+2+1)).re := by
        nlinarith [mul_nonneg hÏ3' (sub_nonneg.2 hGN)]
      have h0 := mul_nonneg (hc0 0) hxnn
      by_cases h2 : 0 â‰¤ (w^2).re
      Â· have h1 := mul_nonneg (hc0 1) h2
        linarith
      Â· push_neg at h2
        have hx13 : w.re â‰¤ 1/3 := by
          by_contra hh
          push_neg at hh
          nlinarith [mul_pos (by linarith : (0:â„) < w.re) (sub_pos.2 hh)]
        have hÏ2' : â€–wâ€–^2 â‰¤ 2/9 := by linarith
        have h1 := hb 2 1
        linarith
  by_contra hcon
  push_neg at hcon
  have hz0 : z â‰  0 := by
    rintro rfl
    norm_num at hcon
  have hq : 0 < Complex.normSq z := Complex.normSq_pos.2 hz0
  have hzw : z * zâ»Â¹ = 1 := mul_inv_cancelâ‚€ hz0
  have hwre : (zâ»Â¹).re = z.re / Complex.normSq z := Complex.inv_re z
  have hwn : â€–zâ»Â¹â€–^2 = (Complex.normSq z)â»Â¹ := by
    rw [Complex.sq_norm, map_invâ‚€]
  have hcond : â€–zâ»Â¹â€–^2 â‰¤ 2/3 * (zâ»Â¹).re := by
    have hdiv : z.re / Complex.normSq z = z.re * (Complex.normSq z)â»Â¹ := div_eq_mul_inv _ _
    rw [hwn, hwre, hdiv]
    have hqi : 0 < (Complex.normSq z)â»Â¹ := inv_pos.2 hq
    nlinarith [mul_nonneg (by linarith : (0:â„) â‰¤ 2/3*z.re - 1) hqi.le]
  generalize zâ»Â¹ = w at hzw hcond
  have hlead : P.coeff P.natDegree = 1 := by
    have h0 : P.coeff P.natDegree â‰  0 := Polynomial.leadingCoeff_ne_zero.2 hne
    rcases hP P.natDegree with h | h
    Â· exact absurd h h0
    Â· exact h
  rw [Polynomial.aeval_def, Polynomial.evalâ‚‚_eq_sum_range] at hz
  simp only [eq_intCast] at hz
  generalize P.natDegree = d at hz hlead
  have hlead' : ((P.coeff d : â„¤) : â„) = 1 := by rw [hlead]; norm_num
  have hzpow : âˆ€ m : â„•, m â‰¤ d â†’ z^(d-m) * w^d = w^m := by
    intro m hm
    have hd : d = (d-m) + m := by omega
    calc z^(d-m) * w^d = z^(d-m) * (w^(d-m) * w^m) := by rw [â† pow_add, â† hd]
      _ = (z*w)^(d-m) * w^m := by rw [mul_pow]; ring
      _ = w^m := by rw [hzw]; simp
  have h1 : âˆ‘ m âˆˆ Finset.range (d+1), (P.coeff (d-m) : â„‚) * w^m = 0 := by
    have h2 : âˆ‘ i âˆˆ Finset.range (d+1), (P.coeff i : â„‚) * z^i * w^d = 0 := by
      rw [â† Finset.sum_mul, hz, zero_mul]
    have h3 := Finset.sum_range_reflect (fun i => (P.coeff i : â„‚) * z^i * w^d) (d+1)
    calc âˆ‘ m âˆˆ Finset.range (d+1), (P.coeff (d-m) : â„‚) * w^m
        = âˆ‘ j âˆˆ Finset.range (d+1), (P.coeff (d+1-1-j) : â„‚) * z^(d+1-1-j) * w^d := by
          refine Finset.sum_congr rfl (fun m hm => ?_)
          have hm' : m â‰¤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
          have e : d+1-1-m = d-m := by omega
          rw [e, mul_assoc, hzpow m hm']
      _ = âˆ‘ j âˆˆ Finset.range (d+1), (P.coeff j : â„‚) * z^j * w^d := h3
      _ = 0 := h2
  have hre : (âˆ‘ m âˆˆ Finset.range (d+1), (P.coeff (d-m) : â„‚) * w^m).re
      = âˆ‘ m âˆˆ Finset.range (d+1), ((P.coeff (d-m) : â„¤) : â„) * (w^m).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have e : ((P.coeff (d-m) : â„¤) : â„‚) = (((P.coeff (d-m) : â„¤) : â„) : â„‚) := by simp
    rw [e, Complex.re_ofReal_mul]
  rw [h1, Complex.zero_re, Finset.sum_range_succ'] at hre
  simp only [Nat.sub_zero, pow_zero, Complex.one_re, mul_one] at hre
  rw [hlead'] at hre
  have hc : âˆ€ m : â„•, 0 â‰¤ ((P.coeff (d-(m+1)) : â„¤) : â„) âˆ§ ((P.coeff (d-(m+1)) : â„¤) : â„) â‰¤ 1 := by
    intro m
    rcases hP (d-(m+1)) with h | h <;> simp [h]
  have hk : 0 < 1 + âˆ‘ m âˆˆ Finset.range d, ((P.coeff (d-(m+1)) : â„¤) : â„) * (w^(m+1)).re :=
    key w hcond (fun m => ((P.coeff (d-(m+1)) : â„¤) : â„)) (fun m => (hc m).1)
      (fun m => (hc m).2) d
  linarith
theorem abs_eval_one_lt_abs_eval_two_aux_placeholder : True := trivial

lemma abs_eval_one_lt_abs_eval_two (Q : Polynomial â„¤) (hdeg : 0 < Q.degree)
    (hroots : âˆ€ z : â„‚, Polynomial.aeval z Q = 0 â†’ z.re < 3 / 2) :
    |Q.eval 1| < |Q.eval 2| := by
  obtain âŸ¨P, hPdefâŸ© : âˆƒ P : Polynomial â„‚, P = Q.map (algebraMap â„¤ â„‚) := âŸ¨_, rflâŸ©
  have hQpos : 0 < Q.natDegree := Polynomial.natDegree_pos_iff_degree_pos.2 hdeg
  have hPdeg : P.natDegree = Q.natDegree := by
    rw [hPdef]
    exact Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap â„¤ â„‚)) Q
  have hPne : P â‰  0 := by
    intro h
    rw [h] at hPdeg
    simp at hPdeg
    omega
  have hlc : P.leadingCoeff â‰  0 := Polynomial.leadingCoeff_ne_zero.2 hPne
  have hcard : Multiset.card P.roots = P.natDegree := by
    first
    | exact (Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits P))
    | exact (IsAlgClosed.splits P) |> fun h => (Polynomial.splits_iff_card_roots.1 h)
    | simpa using (Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits P)).symm
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hev : âˆ€ z : â„‚, P.eval z
      = P.leadingCoeff * ((P.roots.map (fun a => z - a)).prod) := by
    intro z
    have := congrArg (Polynomial.eval z) hfac
    rw [â† this]
    simp [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def]
  have hall : âˆ€ b âˆˆ P.roots, b.re < 3 / 2 := by
    intro b hb
    have hb' := (Polynomial.mem_roots'.1 hb).2
    apply hroots
    rw [Polynomial.aeval_def, â† Polynomial.eval_map, â† hPdef]
    exact hb'
  have step : âˆ€ a : â„‚, a.re < 3 / 2 â†’ â€–(1:â„‚) - aâ€– < â€–(2:â„‚) - aâ€– := by
    intro a ha
    have h1 : â€–(1:â„‚) - aâ€– ^ 2 < â€–(2:â„‚) - aâ€– ^ 2 := by
      rw [â† Complex.normSq_eq_norm_sq, â† Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      nlinarith
    by_contra h
    push_neg at h
    have := pow_le_pow_leftâ‚€ (norm_nonneg _) h 2
    linarith
  have key : âˆ€ s : Multiset â„‚, (âˆ€ a âˆˆ s, a.re < 3 / 2) â†’
      â€–(s.map (fun a => (1:â„‚) - a)).prodâ€– â‰¤ â€–(s.map (fun a => (2:â„‚) - a)).prodâ€– âˆ§
      0 < â€–(s.map (fun a => (2:â„‚) - a)).prodâ€– := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro h
      have ha := h a (Multiset.mem_cons_self a s)
      obtain âŸ¨h1, h2âŸ© := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
      have hs := step a ha
      simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact âŸ¨mul_le_mul hs.le h1 (norm_nonneg _) (norm_nonneg _),
        mul_pos (lt_of_le_of_lt (norm_nonneg _) hs) h2âŸ©
  have hne : P.roots â‰  0 := by
    intro h
    rw [h] at hcard
    simp at hcard
    omega
  obtain âŸ¨a, haâŸ© := Multiset.exists_mem_of_ne_zero hne
  obtain âŸ¨t, htâŸ© := Multiset.exists_cons_of_mem ha
  have hstrict : â€–(P.roots.map (fun a => (1:â„‚) - a)).prodâ€–
      < â€–(P.roots.map (fun a => (2:â„‚) - a)).prodâ€– := by
    rw [ht]
    rw [ht] at hall
    obtain âŸ¨h1, h2âŸ© := key t (fun b hb => hall b (Multiset.mem_cons_of_mem hb))
    have hs := step a (hall a (Multiset.mem_cons_self a t))
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      (mul_lt_mul_of_pos_right hs h2)
  have hlt : â€–P.eval 1â€– < â€–P.eval 2â€– := by
    rw [hev 1, hev 2, norm_mul, norm_mul]
    exact mul_lt_mul_of_pos_left hstrict (norm_pos_iff.2 hlc)
  have e1 : P.eval 1 = ((Q.eval 1 : â„¤) : â„‚) := by
    rw [hPdef, Polynomial.eval_map]
    have := Polynomial.evalâ‚‚_at_apply (p := Q) (algebraMap â„¤ â„‚) (1:â„¤)
    simpa using this
  have e2 : P.eval 2 = ((Q.eval 2 : â„¤) : â„‚) := by
    rw [hPdef, Polynomial.eval_map]
    have := Polynomial.evalâ‚‚_at_apply (p := Q) (algebraMap â„¤ â„‚) (2:â„¤)
    simpa using this
  rw [e1, e2] at hlt
  have : |((Q.eval 1 : â„¤) : â„)| < |((Q.eval 2 : â„¤) : â„)| := by simpa using hlt
  exact_mod_cast this
lemma eval_one_ne_zero (P : Polynomial â„¤) (hP : âˆ€ n : â„•, P.coeff n = 0 âˆ¨ P.coeff n = 1)
    (hne : P â‰  0) : P.eval 1 â‰  0 := by
  intro h
  have h1 : P.eval 1 = âˆ‘ i âˆˆ Finset.range (P.natDegree+1), P.coeff i := by
    rw [Polynomial.eval_eq_sum_range]; simp
  have hlead : P.coeff P.natDegree = 1 := by
    rcases hP P.natDegree with h0 | h0
    Â· exact absurd h0 (Polynomial.leadingCoeff_ne_zero.mpr hne)
    Â· exact h0
  have hle : P.coeff P.natDegree â‰¤ âˆ‘ i âˆˆ Finset.range (P.natDegree+1), P.coeff i :=
    Finset.single_le_sum (f := fun i => P.coeff i)
      (fun i _ => by rcases hP i with h | h <;> rw [h] <;> norm_num)
      (Finset.self_mem_range_succ _)
  omega
lemma not_prime_mul (a b : â„¤) (ha : 2 â‰¤ |a|) (hb : 2 â‰¤ |b|) : Â¬ Prime (a * b) := by
  intro h
  rcases h.irreducible.isUnit_or_isUnit rfl with h1 | h1
  Â· rcases Int.isUnit_iff.mp h1 with h | h
    Â· rw [h] at ha; norm_num at ha
    Â· rw [h] at ha; norm_num at ha
  Â· rcases Int.isUnit_iff.mp h1 with h | h
    Â· rw [h] at hb; norm_num at hb
    Â· rw [h] at hb; norm_num at hb

theorem putnam_2021_a6 :
  (âˆ€ P, (âˆ€ n : â„•, P.coeff n = 0 âˆ¨ P.coeff n = 1) â†’
    (âˆƒ Q R : Polynomial â„¤, Q.degree > 0 âˆ§ R.degree > 0 âˆ§ P = Q * R) â†’
    (P.eval 2 â‰  0 âˆ§ P.eval 2 â‰  1 âˆ§ Â¬Prime (P.eval 2)))
  â†” putnam_2021_a6_solution := by
  refine iff_of_true ?_ trivial
  intro P hcoef âŸ¨Q, R, hQ, hR, hPQRâŸ©
  have hQ0 : Q â‰  0 := by rintro rfl; simp at hQ
  have hR0 : R â‰  0 := by rintro rfl; simp at hR
  have hP0 : P â‰  0 := by rw [hPQR]; exact mul_ne_zero hQ0 hR0
  have h1 := eval_one_ne_zero P hcoef hP0
  have hroots := root_re_lt P hcoef hP0
  have hQroots : âˆ€ z : â„‚, Polynomial.aeval z Q = 0 â†’ z.re < 3 / 2 := by
    intro z hz; apply hroots; rw [hPQR, map_mul, hz, zero_mul]
  have hRroots : âˆ€ z : â„‚, Polynomial.aeval z R = 0 â†’ z.re < 3 / 2 := by
    intro z hz; apply hroots; rw [hPQR, map_mul, hz, mul_zero]
  have hQ1 : Q.eval 1 â‰  0 := by
    intro h; apply h1; rw [hPQR, Polynomial.eval_mul, h, zero_mul]
  have hR1 : R.eval 1 â‰  0 := by
    intro h; apply h1; rw [hPQR, Polynomial.eval_mul, h, mul_zero]
  have hQ2 : 2 â‰¤ |Q.eval 2| := by
    have hâ‚ := abs_eval_one_lt_abs_eval_two Q hQ hQroots
    have hâ‚‚ : 1 â‰¤ |Q.eval 1| := Int.one_le_abs hQ1
    linarith
  have hR2 : 2 â‰¤ |R.eval 2| := by
    have hâ‚ := abs_eval_one_lt_abs_eval_two R hR hRroots
    have hâ‚‚ : 1 â‰¤ |R.eval 1| := Int.one_le_abs hR1
    linarith
  have hP2 : P.eval 2 = Q.eval 2 * R.eval 2 := by rw [hPQR, Polynomial.eval_mul]
  have habs : 4 â‰¤ |P.eval 2| := by
    rw [hP2, abs_mul]; nlinarith
  refine âŸ¨?_, ?_, ?_âŸ©
  Â· intro h; rw [h] at habs; norm_num at habs
  Â· intro h; rw [h] at habs; norm_num at habs
  Â· rw [hP2]; exact not_prime_mul _ _ hQ2 hR2

#print axioms putnam_2021_a6
