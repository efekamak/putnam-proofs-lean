import Mathlib

-- The answer below is PutnamBench's reference answer, given to the prover.
noncomputable abbrev putnam_2024_a4_solution : Set â„• := {7}
/--
Find all primes $p > 5$ for which there exists an integer $a$ and an integer $r$ satisfying $1 \le r \le p - 1$ with the following property:
the sequence $1, a, a^2, ..., a^{p-5}$ can be rearranged to form a sequence $b_0, ..., b_{p-5}$ such that $b_n - b_{n-1} - r$ is divisible by $p$ for $1 \le n \le p - 5$.
-/
lemma seven_works :
    (7:â„•).Prime âˆ§ 5 < (7:â„•) âˆ§ âˆƒ a r : â„¤, 1 â‰¤ r âˆ§ r â‰¤ ((7:â„•):â„¤) - 1 âˆ§
      âˆƒ e : â„• â†’ â„•, Set.BijOn e (Set.Icc 0 ((7:â„•) - 5 : â„•)) (Set.Icc 0 ((7:â„•) - 5 : â„•)) âˆ§
        âˆ€ n, 1 â‰¤ n âˆ§ n â‰¤ ((7:â„•) - 5 : â„•) â†’
          ((7:â„•) : â„¤) âˆ£ a ^ (e n : â„•) - a ^ (e (n - 1) : â„•) - r := by
  refine âŸ¨by norm_num, by norm_num, 3, 1, by norm_num, by norm_num,
    fun n => if n = 1 then 2 else if n = 2 then 1 else n, ?_, ?_âŸ©
  Â· have h : (7:â„•) - 5 = 2 := rfl
    rw [h]
    refine âŸ¨?_, ?_, ?_âŸ©
    Â· intro x hx
      simp only [Set.mem_Icc] at hx âŠ¢
      split_ifs <;> omega
    Â· intro x hx y hy hxy
      simp only [Set.mem_Icc, Finset.mem_coe] at hx hy
      simp only at hxy
      split_ifs at hxy <;> omega
    Â· intro y hy
      simp only [Set.mem_Icc] at hy
      obtain âŸ¨_, hy2âŸ© := hy
      interval_cases y
      Â· exact âŸ¨0, by simp, by simpâŸ©
      Â· exact âŸ¨2, by simp, by simpâŸ©
      Â· exact âŸ¨1, by simp, by simpâŸ©
  Â· intro n hn
    obtain âŸ¨h1, h2âŸ© := hn
    have : n â‰¤ 2 := h2
    interval_cases n <;> norm_num

lemma r_cast_ne_zero (p : â„•) [Fact p.Prime] (r : â„¤) (hr1 : 1 â‰¤ r) (hr2 : r â‰¤ (p : â„¤) - 1) :
    (r : ZMod p) â‰  0 := by
  intro h
  have hd : (p : â„¤) âˆ£ r := (ZMod.intCast_zmod_eq_zero_iff_dvd r p).mp h
  have hle : (p : â„¤) â‰¤ r := Int.le_of_dvd (by omega) hd
  omega

lemma images_eq (p : â„•) [Fact p.Prime] (h5 : 5 < p) (a r : â„¤) (e : â„• â†’ â„•)
    (he : Set.BijOn e (Set.Icc 0 (p - 5 : â„•)) (Set.Icc 0 (p - 5 : â„•)))
    (hdiv : âˆ€ n, 1 â‰¤ n âˆ§ n â‰¤ (p - 5 : â„•) â†’
      (p : â„¤) âˆ£ a ^ (e n : â„•) - a ^ (e (n - 1) : â„•) - r) :
    (Finset.range (p - 4)).image (fun i : â„• => (a : ZMod p) ^ i) =
      (Finset.range (p - 4)).image
        (fun n : â„• => (a : ZMod p) ^ (e 0) + (n : ZMod p) * (r : ZMod p)) := by
  have key : âˆ€ n : â„•, n â‰¤ p - 5 â†’
      (a : ZMod p) ^ (e n) = (a : ZMod p) ^ (e 0) + (n : ZMod p) * (r : ZMod p) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := hdiv (k + 1) âŸ¨by omega, hkâŸ©
      rw [Nat.add_sub_cancel] at h1
      have h2 : ((a ^ e (k + 1) - a ^ e k - r : â„¤) : ZMod p) = 0 := by
        first
          | exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h1
          | exact (ZMod.intCast_eq_zero_iff_dvd _ _ _).mpr h1
          | exact (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr h1
      push_cast at h2
      have h3 := ih (by omega)
      push_cast
      linear_combination h2 + h3
  have himg : (Finset.range (p - 4)).image e = Finset.range (p - 4) := by
    apply Finset.coe_injective
    rw [Finset.coe_image]
    have : (â†‘(Finset.range (p - 4)) : Set â„•) = Set.Icc 0 (p - 5) := by
      ext x
      simp only [Finset.coe_range, Set.mem_Iio, Set.mem_Icc]
      omega
    rw [this]
    exact he.image_eq
  calc (Finset.range (p - 4)).image (fun i : â„• => (a : ZMod p) ^ i)
      = ((Finset.range (p - 4)).image e).image (fun i : â„• => (a : ZMod p) ^ i) := by
        rw [himg]
    _ = (Finset.range (p - 4)).image ((fun i : â„• => (a : ZMod p) ^ i) âˆ˜ e) :=
        Finset.image_image
    _ = _ := by
        apply Finset.image_congr
        intro n hn
        simp only [Finset.coe_range, Set.mem_Iio] at hn
        exact key n (by omega)

lemma order_eq (p : â„•) [Fact p.Prime] (hp : 11 â‰¤ p) (a b r : ZMod p) (hr : r â‰  0)
    (h : (Finset.range (p - 4)).image (fun i : â„• => a ^ i) =
      (Finset.range (p - 4)).image (fun n : â„• => b + (n : ZMod p) * r)) :
    orderOf a = p - 1 := by
  have hinj : Set.InjOn (fun n : â„• => b + (n : ZMod p) * r) â†‘(Finset.range (p - 4)) := by
    intro n hn m hm hnm
    simp only [Finset.coe_range, Set.mem_Iio] at hn hm
    have h1 : (n : ZMod p) = (m : ZMod p) :=
      mul_right_cancelâ‚€ hr (add_left_cancel hnm)
    have h2 := (ZMod.natCast_eq_natCast_iff' n m p).mp h1
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  have hcard : ((Finset.range (p - 4)).image (fun i : â„• => a ^ i)).card
      = (Finset.range (p - 4)).card := by
    rw [h, Finset.card_image_of_injOn hinj]
  have hainj : Set.InjOn (fun i : â„• => a ^ i) â†‘(Finset.range (p - 4)) :=
    Finset.card_image_iff.mp hcard
  have ha : a â‰  0 := by
    intro ha0
    have h12 : (1 : â„•) = 2 := hainj
      (by simp only [Finset.coe_range, Set.mem_Iio]; omega)
      (by simp only [Finset.coe_range, Set.mem_Iio]; omega)
      (by simp [ha0])
    omega
  have hdvd : orderOf a âˆ£ p - 1 := ZMod.orderOf_dvd_card_sub_one ha
  have hne : orderOf a â‰  0 := ne_zero_of_dvd_ne_zero (by omega) hdvd
  have hge : p - 4 â‰¤ orderOf a := by
    by_contra hlt
    have h0 : orderOf a = 0 := hainj
      (by simp only [Finset.coe_range, Set.mem_Iio]; omega)
      (by simp only [Finset.coe_range, Set.mem_Iio]; omega)
      (show a ^ (orderOf a) = a ^ 0 by rw [pow_orderOf_eq_one, pow_zero])
    exact hne h0
  obtain âŸ¨k, hkâŸ© := hdvd
  rcases k with _ | _ | k
  Â· simp at hk; omega
  Â· simp at hk; omega
  Â· exfalso
    have : orderOf a * 2 â‰¤ orderOf a * (k + 1 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

lemma complement_ap (p : â„•) [Fact p.Prime] (hp : 11 â‰¤ p) (a b r : ZMod p) (hr : r â‰  0)
    (hord : orderOf a = p - 1)
    (h : (Finset.range (p - 4)).image (fun i : â„• => a ^ i) =
      (Finset.range (p - 4)).image (fun n : â„• => b + (n : ZMod p) * r)) :
    ({0, aâ»Â¹, aâ»Â¹ ^ 2, aâ»Â¹ ^ 3} : Finset (ZMod p)) =
      {b + ((p - 4 : â„•) : ZMod p) * r, b + ((p - 4 : â„•) : ZMod p) * r + r,
       b + ((p - 4 : â„•) : ZMod p) * r + 2 * r, b + ((p - 4 : â„•) : ZMod p) * r + 3 * r} := by
  have c4 : âˆ€ x y z w : ZMod p, ({x,y,z,w} : Finset (ZMod p)).card â‰¤ 4 := by
    intro x y z w
    have h1 := Finset.card_insert_le x {y,z,w}
    have h2 := Finset.card_insert_le y {z,w}
    have h3 := Finset.card_insert_le z {w}
    have h4 := Finset.card_singleton w
    omega
  set S := (Finset.range (p - 4)).image (fun i : â„• => a ^ i) with hS
  have hScard : S.card â‰¤ p - 4 := by
    calc S.card â‰¤ (Finset.range (p - 4)).card := Finset.card_image_le
      _ = p - 4 := Finset.card_range _
  have hC : 4 â‰¤ (Finset.univ \ S).card := by
    have := Finset.le_card_sdiff S Finset.univ
    rw [Finset.card_univ, ZMod.card] at this
    omega
  have h1 : a ^ (p - 1) = 1 := by
    rw [â† hord]; exact pow_orderOf_eq_one a
  have key : âˆ€ i k, i + k = p - 1 â†’ a ^ i = aâ»Â¹ ^ k := by
    intro i k hik
    rw [inv_pow]
    apply eq_inv_of_mul_eq_one_left
    rw [â† pow_add, hik, h1]
  have hprim : IsPrimitiveRoot a (p - 1) := by
    rw [â† hord]; exact IsPrimitiveRoot.orderOf a
  haveI : NeZero (p - 1) := âŸ¨by omegaâŸ©
  have sub1 : Finset.univ \ S âŠ† ({0, aâ»Â¹, aâ»Â¹ ^ 2, aâ»Â¹ ^ 3} : Finset (ZMod p)) := by
    intro x hx
    have hxS : x âˆ‰ S := (Finset.mem_sdiff.mp hx).2
    by_cases hx0 : x = 0
    Â· simp [hx0]
    Â· obtain âŸ¨i, hi, rflâŸ© := hprim.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
      have hi4 : Â¬ i < p - 4 := fun hlt =>
        hxS (Finset.mem_image.mpr âŸ¨i, Finset.mem_range.mpr hlt, rflâŸ©)
      have : i + 3 = p - 1 âˆ¨ i + 2 = p - 1 âˆ¨ i + 1 = p - 1 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases this with h' | h' | h'
      Â· right; right; right; exact key i 3 h'
      Â· right; right; left; exact key i 2 h'
      Â· right; left; rw [key i 1 h', pow_one]
  have sub2 : Finset.univ \ S âŠ† ({b + ((p - 4 : â„•) : ZMod p) * r,
      b + ((p - 4 : â„•) : ZMod p) * r + r,
      b + ((p - 4 : â„•) : ZMod p) * r + 2 * r,
      b + ((p - 4 : â„•) : ZMod p) * r + 3 * r} : Finset (ZMod p)) := by
    intro x hx
    have hxS : x âˆ‰ S := (Finset.mem_sdiff.mp hx).2
    obtain âŸ¨n, hn, hxnâŸ© : âˆƒ n : â„•, n < p âˆ§ x = b + (n : ZMod p) * r := by
      refine âŸ¨((x - b) * râ»Â¹).val, ZMod.val_lt _, ?_âŸ©
      rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancelâ‚€ hr]
      ring
    have hn4 : Â¬ n < p - 4 := fun hlt => hxS (by
      rw [h]
      exact Finset.mem_image.mpr âŸ¨n, Finset.mem_range.mpr hlt, hxn.symmâŸ©)
    obtain âŸ¨k, rflâŸ© : âˆƒ k, n = p - 4 + k := âŸ¨n - (p - 4), by omegaâŸ©
    have hk : k = 0 âˆ¨ k = 1 âˆ¨ k = 2 âˆ¨ k = 3 := by omega
    rw [Nat.cast_add] at hxn
    generalize ((p - 4 : â„•) : ZMod p) = M at hxn âŠ¢
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hk with rfl | rfl | rfl | rfl
    Â· left; rw [hxn]; push_cast; ring
    Â· right; left; rw [hxn]; push_cast; ring
    Â· right; right; left; rw [hxn]; push_cast; ring
    Â· right; right; right; rw [hxn]; push_cast; ring
  have e1 := Finset.eq_of_subset_of_card_le sub1 ((c4 _ _ _ _).trans hC)
  have e2 := Finset.eq_of_subset_of_card_le sub2 ((c4 _ _ _ _).trans hC)
  rw [â† e1, â† e2]

lemma no_ap_complement (p : â„•) [Fact p.Prime] (hp : 11 â‰¤ p) (a c r : ZMod p) (hr : r â‰  0)
    (hord : orderOf a = p - 1)
    (h : ({0, aâ»Â¹, aâ»Â¹ ^ 2, aâ»Â¹ ^ 3} : Finset (ZMod p)) =
      {c, c + r, c + 2 * r, c + 3 * r}) : False := by
  have hnat : âˆ€ n : â„•, 0 < n â†’ n < 11 â†’ ((n : â„•) : ZMod p) â‰  0 := by
    intro n h0 h1 hz
    rw [ZMod.natCast_eq_zero_iff] at hz
    have := Nat.le_of_dvd h0 hz
    omega
  have h3 : (3 : ZMod p) â‰  0 := by exact_mod_cast hnat 3 (by norm_num) (by norm_num)
  have h5 : (5 : ZMod p) â‰  0 := by exact_mod_cast hnat 5 (by norm_num) (by norm_num)
  have h7 : (7 : ZMod p) â‰  0 := by exact_mod_cast hnat 7 (by norm_num) (by norm_num)
  have hr2 : r ^ 2 â‰  0 := pow_ne_zero 2 hr
  have ha0 : a â‰  0 := by
    intro h0
    have : a ^ (p - 1) = 1 := hord â–¸ pow_orderOf_eq_one a
    rw [h0, zero_pow (by omega)] at this
    exact zero_ne_one this
  have hx0 : aâ»Â¹ â‰  0 := inv_ne_zero ha0
  have hx1 : aâ»Â¹ â‰  1 := by
    intro h1
    have : a = 1 := inv_eq_one.mp h1
    exact pow_ne_one_of_lt_orderOf (x := a) (n := 1) one_ne_zero (by omega) (by simp [this])
  have hx2 : aâ»Â¹ ^ 2 â‰  1 := by
    intro h1
    rw [inv_pow, inv_eq_one] at h1
    exact pow_ne_one_of_lt_orderOf (x := a) (n := 2) two_ne_zero (by omega) h1
  generalize aâ»Â¹ = x at h hx0 hx1 hx2
  have d12 : x â‰  x ^ 2 := by
    intro e
    have : x * (x - 1) = 0 := by linear_combination -e
    rcases mul_eq_zero.mp this with h' | h'
    Â· exact hx0 h'
    Â· exact hx1 (sub_eq_zero.mp h')
  have d13 : x â‰  x ^ 3 := by
    intro e
    have : x * (x ^ 2 - 1) = 0 := by linear_combination -e
    rcases mul_eq_zero.mp this with h' | h'
    Â· exact hx0 h'
    Â· exact hx2 (sub_eq_zero.mp h')
  have d23 : x ^ 2 â‰  x ^ 3 := by
    intro e
    have : x ^ 2 * (x - 1) = 0 := by linear_combination -e
    rcases mul_eq_zero.mp this with h' | h'
    Â· exact hx0 ((pow_eq_zero_iff two_ne_zero).mp h')
    Â· exact hx1 (sub_eq_zero.mp h')
  have m0 : (0 : ZMod p) âˆˆ ({c, c + r, c + 2 * r, c + 3 * r} : Finset (ZMod p)) := by
    rw [â† h]; simp
  have m1 : x âˆˆ ({c, c + r, c + 2 * r, c + 3 * r} : Finset (ZMod p)) := by
    rw [â† h]; simp
  have m2 : x ^ 2 âˆˆ ({c, c + r, c + 2 * r, c + 3 * r} : Finset (ZMod p)) := by
    rw [â† h]; simp
  have m3 : x ^ 3 âˆˆ ({c, c + r, c + 2 * r, c + 3 * r} : Finset (ZMod p)) := by
    rw [â† h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at m0 m1 m2 m3
  have hc : c = 0 âˆ¨ c = -r âˆ¨ c = -(2 * r) âˆ¨ c = -(3 * r) := by
    rcases m0 with h0 | h0 | h0 | h0
    Â· left; linear_combination -h0
    Â· right; left; linear_combination -h0
    Â· right; right; left; linear_combination -h0
    Â· right; right; right; linear_combination -h0
  clear h m0
  rcases hc with rfl | rfl | rfl | rfl <;>
  rcases m1 with e1 | e1 | e1 | e1 <;>
  (try (exact hx0 (by linear_combination e1))) <;>
  rcases m2 with e2 | e2 | e2 | e2 <;>
  (try (exact hx0 ((pow_eq_zero_iff two_ne_zero).mp (by linear_combination e2)))) <;>
  (try (exact d12 (by linear_combination e1 - e2))) <;>
  rcases m3 with e3 | e3 | e3 | e3 <;>
  (try (exact hx0 ((pow_eq_zero_iff three_ne_zero).mp (by linear_combination e3)))) <;>
  (try (exact d13 (by linear_combination e1 - e3))) <;>
  (try (exact d23 (by linear_combination e2 - e3))) <;>
  (have q : x * x ^ 3 = x ^ 2 * x ^ 2 := by ring
   rw [e3, e2, e1] at q
   first
    | exact hr2 (by linear_combination q)
    | exact hr2 (by linear_combination -q)
    | exact mul_ne_zero h3 hr2 (by linear_combination q)
    | exact mul_ne_zero h3 hr2 (by linear_combination -q)
    | exact mul_ne_zero h5 hr2 (by linear_combination q)
    | exact mul_ne_zero h5 hr2 (by linear_combination -q)
    | exact mul_ne_zero h7 hr2 (by linear_combination q)
    | exact mul_ne_zero h7 hr2 (by linear_combination -q))

theorem putnam_2024_a4 :
    {p : â„• | p.Prime âˆ§ 5 < p âˆ§ âˆƒ a r : â„¤, 1 â‰¤ r âˆ§ r â‰¤ p - 1 âˆ§
      âˆƒ e : â„• â†’ â„•, Set.BijOn e (Set.Icc 0 (p - 5 : â„•)) (Set.Icc 0 (p - 5 : â„•)) âˆ§
        âˆ€ n, 1 â‰¤ n âˆ§ n â‰¤ (p - 5 : â„•) â†’
          (p : â„¤) âˆ£ a ^ (e n : â„•) - a ^ (e (n - 1) : â„•) - r} =
    putnam_2024_a4_solution := by
  ext p
  simp only [putnam_2024_a4_solution, Set.mem_singleton_iff, Set.mem_setOf_eq]
  constructor
  Â· rintro âŸ¨hprime, h5, a, r, hr1, hr2, e, he, hdivâŸ©
    by_contra hne
    have h11 : 11 â‰¤ p := by
      by_contra h
      push_neg at h
      interval_cases p
      all_goals first | exact hne rfl | (norm_num at hprime)
    haveI : Fact p.Prime := âŸ¨hprimeâŸ©
    have hr0 := r_cast_ne_zero p r hr1 hr2
    have himg := images_eq p h5 a r e he hdiv
    have hord := order_eq p h11 _ _ _ hr0 himg
    have hcomp := complement_ap p h11 _ _ _ hr0 hord himg
    exact no_ap_complement p h11 _ _ _ hr0 hord hcomp
  Â· rintro rfl
    exact seven_works

#print axioms putnam_2024_a4
