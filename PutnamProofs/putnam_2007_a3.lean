import Mathlib

open Set
open scoped Nat

-- The answer below is PutnamBench's reference answer, given to the prover.
abbrev putnam_2007_a3_solution : â„• â†’ â„š := fun k â†¦ (k)! * (k + 1)! / ((3 * k + 1) * (2 * k)!)
/--
Let $k$ be a positive integer. Suppose that the integers $1, 2, 3, \dots, 3k+1$ are written down in random order. What is the probability that at no time during this process, the sum of the integers that have been written up to that time is a positive integer divisible by $3$? Your answer should be in closed form, but may include factorials.
-/
lemma perms_ncard_eq (k : â„•) (perms : Set (Fin (3 * k + 1) â†’ â„¤))
    (hperms : perms = {f : Fin (3 * k + 1) â†’ â„¤ | âˆ€ y âˆˆ Icc 1 (3 * k + 1), âˆƒ! x : Fin (3 * k + 1), f x = y}) :
    perms.ncard = (3 * k + 1)! := by
  subst hperms
  have key : âˆ€ n : â„•, {f : Fin n â†’ â„¤ | âˆ€ y âˆˆ Icc 1 n, âˆƒ! x : Fin n, f x = y}.ncard = n ! := by
    intro n
    have h : {f : Fin n â†’ â„¤ | âˆ€ y âˆˆ Icc 1 n, âˆƒ! x : Fin n, f x = y}
        = Set.range (fun (e : Equiv.Perm (Fin n)) (x : Fin n) => ((e x : â„•) : â„¤) + 1) := by
      ext f
      simp only [mem_setOf_eq, mem_range]
      constructor
      Â· intro hf
        have hg : âˆ€ i : Fin n, âˆƒ! x, f x = ((i.val + 1 : â„•) : â„¤) :=
          fun i => hf _ (mem_Icc.mpr âŸ¨by omega, by have := i.isLt; omegaâŸ©)
        choose g hg1 using fun i => (hg i).exists
        have ginj : Function.Injective g := by
          intro a b hab
          have := hg1 a
          rw [hab, hg1 b] at this
          apply Fin.ext
          omega
        let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp ginj)
        refine âŸ¨e.symm, funext fun x => ?_âŸ©
        have h1 : g (e.symm x) = x := e.apply_symm_apply x
        have h2 := hg1 (e.symm x)
        rw [h1] at h2
        rw [h2]
        push_cast
        ring
      Â· rintro âŸ¨e, rflâŸ© y hy
        rw [mem_Icc] at hy
        obtain âŸ¨h1, h2âŸ© := hy
        refine âŸ¨e.symm âŸ¨y - 1, by omegaâŸ©, ?_, ?_âŸ©
        Â· show ((e (e.symm âŸ¨y - 1, by omegaâŸ©) : â„•) : â„¤) + 1 = (y : â„¤)
          rw [Equiv.apply_symm_apply]
          show ((y - 1 : â„•) : â„¤) + 1 = (y : â„¤)
          omega
        Â· intro x hx
          have hx' : ((e x : â„•) : â„¤) + 1 = (y : â„¤) := hx
          apply e.injective
          rw [Equiv.apply_symm_apply]
          apply Fin.ext
          show (e x : â„•) = y - 1
          omega
    have hinj : Function.Injective
        (fun (e : Equiv.Perm (Fin n)) (x : Fin n) => ((e x : â„•) : â„¤) + 1) := by
      intro a b hab
      apply Equiv.ext
      intro x
      have : ((a x : â„•) : â„¤) + 1 = ((b x : â„•) : â„¤) + 1 := congrFun hab x
      apply Fin.ext
      omega
    rw [h, â† Nat.card_coe_set_eq, Nat.card_range_of_injective hinj,
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  exact key _

lemma good_ncard_eq_list_count (k : â„•)
    (perms : Set (Fin (3 * k + 1) â†’ â„¤))
    (goodperms : Set (Fin (3 * k + 1) â†’ â„¤))
    (hgoodperms : goodperms = {f âˆˆ perms | Â¬âˆƒ j : Fin (3 * k + 1), 3 âˆ£ âˆ‘ i : Fin (3 * k + 1), ite (i â‰¤ j) (f i) 0})
    (hperms : perms = {f : Fin (3 * k + 1) â†’ â„¤ | âˆ€ y âˆˆ Icc 1 (3 * k + 1), âˆƒ! x : Fin (3 * k + 1), f x = y}) :
    goodperms.ncard =
      ((List.range (3 * k + 1)).map (fun i : â„• => (i : â„¤) + 1)).permutations.countP
        (fun l => (List.range l.length).all (fun j => (l.take (j + 1)).sum % 3 != 0)) := by
  obtain âŸ¨p, hpâŸ© : âˆƒ p : List â„¤ â†’ Bool, p = fun l => (List.range l.length).all (fun j => (l.take (j + 1)).sum % 3 != 0) := âŸ¨_, rflâŸ©
  rw [â† hp]
  obtain âŸ¨L, hLâŸ© : âˆƒ L : List â„¤, L = (List.range (3 * k + 1)).map (fun i : â„• => (i : â„¤) + 1) := âŸ¨_, rflâŸ©
  rw [â† hL]
  have hLlen : L.length = 3 * k + 1 := by simp [hL]
  have hLnd : L.Nodup := by
    rw [hL]
    exact List.nodup_range.map (fun a b h => by simpa using h)
  have hLmem : âˆ€ z : â„¤, z âˆˆ L â†” 1 â‰¤ z âˆ§ z â‰¤ 3 * (k : â„¤) + 1 := by
    intro z
    rw [hL]
    simp only [List.mem_map, List.mem_range]
    constructor
    Â· rintro âŸ¨i, hi, rflâŸ©
      omega
    Â· rintro âŸ¨h1, h2âŸ©
      exact âŸ¨(z - 1).toNat, by omega, by omegaâŸ©
  have hpm : âˆ€ f, f âˆˆ perms â†” âˆ€ z : â„¤, 1 â‰¤ z â†’ z â‰¤ 3 * (k : â„¤) + 1 â†’ âˆƒ! x, f x = z := by
    intro f
    rw [hperms]
    simp only [mem_setOf_eq, mem_Icc]
    constructor
    Â· intro h z h1 h2
      obtain âŸ¨y, rflâŸ© : âˆƒ y : â„•, (y : â„¤) = z := âŸ¨z.toNat, by omegaâŸ©
      exact h y âŸ¨by omega, by omegaâŸ©
    Â· intro h y hy
      obtain âŸ¨hy1, hy2âŸ© := hy
      apply h <;> omega
  have h3 : âˆ€ f, f âˆˆ perms â†” (List.ofFn f).Perm L := by
    intro f
    rw [hpm]
    constructor
    Â· intro h
      have hsub : L âŠ† List.ofFn f := by
        intro z hz
        have hz' := (hLmem z).1 hz
        obtain âŸ¨x, hx, -âŸ© := h z hz'.1 hz'.2
        exact List.mem_ofFn.2 âŸ¨x, hxâŸ©
      exact ((hLnd.subperm hsub).perm_of_length_le (by simp [hLlen])).symm
    Â· intro h z h1 h2
      have hinj : Function.Injective f := List.nodup_ofFn.1 (h.nodup_iff.2 hLnd)
      obtain âŸ¨x, hxâŸ© := List.mem_ofFn.1 (h.mem_iff.2 ((hLmem z).2 âŸ¨h1, h2âŸ©))
      exact âŸ¨x, hx, fun x' hx' => hinj (hx'.trans hx.symm)âŸ©
  have key : âˆ€ (n : â„•) (f : Fin n â†’ â„¤) (m : â„•), m â‰¤ n â†’
      ((List.ofFn f).take m).sum = âˆ‘ i : Fin n, if i.val < m then f i else 0 := by
    intro n f m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.sum_take_succ _ _ (by simp; omega), ih (by omega)]
      have : âˆ€ i : Fin n, (if i.val < m + 1 then f i else 0) = (if i.val < m then f i else 0) + (if i = âŸ¨m, by omegaâŸ© then f i else 0) := by
        intro i
        by_cases h : i = âŸ¨m, by omegaâŸ©
        Â· subst h; simp
        Â· have : i.val â‰  m := fun e => h (Fin.ext e)
          rw [if_neg h, add_zero]
          by_cases h2 : i.val < m
          Â· rw [if_pos h2, if_pos (by omega)]
          Â· rw [if_neg h2, if_neg (by omega)]
      rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), List.getElem_ofFn]
  have hsum : âˆ€ (f : Fin (3 * k + 1) â†’ â„¤) (j : Fin (3 * k + 1)),
      (âˆ‘ i : Fin (3 * k + 1), ite (i â‰¤ j) (f i) 0) = ((List.ofFn f).take (j.val + 1)).sum := by
    intro f j
    rw [key _ f (j.val + 1) (by omega)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : i â‰¤ j
    Â· have h' := Fin.le_def.1 h
      rw [if_pos h, if_pos (by omega)]
    Â· have h' := mt Fin.le_def.2 h
      rw [if_neg h, if_neg (by omega)]
  have h4 : âˆ€ f : Fin (3 * k + 1) â†’ â„¤, (Â¬âˆƒ j : Fin (3 * k + 1), 3 âˆ£ âˆ‘ i : Fin (3 * k + 1), ite (i â‰¤ j) (f i) 0) â†” p (List.ofFn f) = true := by
    intro f
    rw [hp]
    simp only [List.all_eq_true, List.mem_range, List.length_ofFn, bne_iff_ne, ne_eq]
    constructor
    Â· intro h j hj hc
      refine h âŸ¨âŸ¨j, hjâŸ©, ?_âŸ©
      rw [hsum f âŸ¨j, hjâŸ©]
      exact Int.dvd_of_emod_eq_zero hc
    Â· rintro h âŸ¨j, hdâŸ©
      rw [hsum f j] at hd
      exact h j.val j.isLt (Int.emod_eq_zero_of_dvd hd)
  have aux : âˆ€ (n : â„•) (l : List â„¤), l.length = n â†’ âˆƒ f : Fin n â†’ â„¤, List.ofFn f = l := by
    intro n l h
    subst h
    exact âŸ¨l.get, List.ofFn_get lâŸ©
  have himg : List.ofFn '' goodperms = â†‘(L.permutations.filter p).toFinset := by
    ext l
    simp only [Set.mem_image, Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_permutations]
    constructor
    Â· rintro âŸ¨f, hf, rflâŸ©
      rw [hgoodperms] at hf
      exact âŸ¨(h3 f).1 hf.1, (h4 f).1 hf.2âŸ©
    Â· rintro âŸ¨hl, hplâŸ©
      obtain âŸ¨f, rflâŸ© := aux (3 * k + 1) l (hl.length_eq.trans hLlen)
      exact âŸ¨f, by rw [hgoodperms]; exact âŸ¨(h3 f).2 hl, (h4 f).2 hplâŸ©, rflâŸ©
  rw [â† Set.ncard_image_of_injective _ List.ofFn_injective, himg, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup ((List.nodup_permutations L hLnd).filter _),
    List.countP_eq_length_filter]
def Gpre : â„¤ â†’ List â„¤ â†’ Prop
  | _, [] => True
  | s, a :: t => (s + a) % 3 â‰  0 âˆ§ Gpre (s + a) t

lemma Gpre_take (l : List â„¤) : âˆ€ s : â„¤,
    (âˆ€ j < l.length, (s + (l.take (j + 1)).sum) % 3 â‰  0) â†” Gpre s l := by
  induction l with
  | nil => intro s; simp [Gpre]
  | cons a t ih =>
    intro s
    rw [Gpre, â† ih]
    constructor
    Â· intro h
      refine âŸ¨by simpa using h 0 (by simp), fun j hj => ?_âŸ©
      have := h (j + 1) (by simpa using hj)
      simpa [add_assoc] using this
    Â· rintro âŸ¨h0, h1âŸ© j hj
      cases j with
      | zero => simpa using h0
      | succ j =>
        have := h1 j (by simpa using hj)
        simpa [add_assoc] using this

lemma Gpre_congr (m : List â„¤) : âˆ€ s s' : â„¤, s % 3 = s' % 3 â†’
    (Gpre s m â†” Gpre s' (m.map (Â· % 3))) := by
  induction m with
  | nil => intro s s' _; simp [Gpre]
  | cons a t ih =>
    intro s s' h
    have h' : (s + a) % 3 = (s' + a % 3) % 3 := by omega
    simp only [List.map_cons, Gpre]
    rw [h', ih _ _ h']

lemma Gpre_mod (s s' : â„¤) (h : s % 3 = s' % 3) (m : List â„¤) : Gpre s m â†” Gpre s' m := by
  induction m generalizing s s' with
  | nil => simp [Gpre]
  | cons a t ih =>
    have h' : (s + a) % 3 = (s' + a) % 3 := by omega
    simp only [Gpre]
    rw [h', ih _ _ h']

lemma Gpre_filter (m : List â„¤) (hm : âˆ€ x âˆˆ m, x = 0 âˆ¨ x = 1 âˆ¨ x = 2) :
    âˆ€ s : â„¤, s % 3 â‰  0 â†’ (Gpre s m â†” Gpre s (m.filter (Â· != 0))) := by
  induction m with
  | nil => intro s _; simp
  | cons a t ih =>
    have ht : âˆ€ x âˆˆ t, x = 0 âˆ¨ x = 1 âˆ¨ x = 2 := fun x hx => hm x (List.mem_cons_of_mem _ hx)
    intro s hs
    by_cases h : a = 0
    Â· subst h
      rw [Gpre, add_zero, List.filter_cons_of_neg (by simp), â† ih ht s hs]
      exact âŸ¨fun h => h.2, fun h => âŸ¨hs, hâŸ©âŸ©
    Â· rw [List.filter_cons_of_pos (by simpa using h), Gpre, Gpre]
      exact and_congr_right (fun h' => ih ht _ h')

lemma Gpre_bounds (m : List â„¤) (hm : âˆ€ x âˆˆ m, x = 1 âˆ¨ x = 2) :
    (Gpre 1 m â†’ m.count 2 â‰¤ m.count 1 âˆ§ m.count 1 â‰¤ m.count 2 + 1) âˆ§
    (Gpre 2 m â†’ m.count 1 â‰¤ m.count 2 âˆ§ m.count 2 â‰¤ m.count 1 + 1) := by
  induction m with
  | nil => simp
  | cons a t ih =>
    obtain âŸ¨ih1, ih2âŸ© := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    rcases hm a List.mem_cons_self with rfl | rfl
    Â· constructor
      Â· intro h
        rw [Gpre] at h
        have := ih2 ((Gpre_mod _ 2 (by norm_num) t).1 h.2)
        simp [List.count_cons]
        omega
      Â· intro h
        rw [Gpre] at h
        exact absurd (by norm_num) h.1
    Â· constructor
      Â· intro h
        rw [Gpre] at h
        exact absurd (by norm_num) h.1
      Â· intro h
        rw [Gpre] at h
        have := ih1 ((Gpre_mod _ 1 (by norm_num) t).1 h.2)
        simp [List.count_cons]
        omega

lemma Gpre_exact (n : â„•) : âˆ€ m : List â„¤, (âˆ€ x âˆˆ m, x = 1 âˆ¨ x = 2) â†’ Gpre 1 m â†’
    m.count 1 = n â†’ m.count 2 = n â†’ m = (List.replicate n [1, 2]).flatten := by
  induction n with
  | zero =>
    intro m hm _ h1 h2
    cases m with
    | nil => simp
    | cons a t =>
      rcases hm a List.mem_cons_self with rfl | rfl
      Â· simp at h1
      Â· simp at h2
  | succ n ih =>
    intro m hm hg h1 h2
    cases m with
    | nil => simp at h1
    | cons a t =>
      rw [Gpre] at hg
      rcases hm a List.mem_cons_self with rfl | rfl
      Â· have hg2 := (Gpre_mod _ 2 (by norm_num) t).1 hg.2
        cases t with
        | nil => simp at h2
        | cons b u =>
          rw [Gpre] at hg2
          rcases hm b (by simp) with rfl | rfl
          Â· exact absurd (by norm_num) hg2.1
          Â· have hu : âˆ€ x âˆˆ u, x = 1 âˆ¨ x = 2 := fun x hx => hm x (by simp [hx])
            simp [List.count_cons] at h1 h2
            have := ih u hu ((Gpre_mod _ 1 (by norm_num) u).1 hg2.2) (by omega) (by omega)
            rw [List.replicate_succ, List.flatten_cons, â† this]
            rfl
      Â· exact absurd (by norm_num) hg.1

lemma Gpre_pat (n : â„•) : Gpre 1 (List.replicate n ([1, 2] : List â„¤)).flatten := by
  induction n with
  | zero => simp [Gpre]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    show Gpre 1 (1 :: 2 :: (List.replicate n ([1, 2] : List â„¤)).flatten)
    rw [Gpre, Gpre]
    exact âŸ¨by norm_num, by norm_num, (Gpre_mod _ _ (by norm_num) _).1 ihâŸ©

lemma Gpre_final (k : â„•) (m : List â„¤) (hm : âˆ€ x âˆˆ m, x = 1 âˆ¨ x = 2)
    (h1 : m.count 1 = k + 1) (h2 : m.count 2 = k) :
    Gpre 0 m â†” m = 1 :: (List.replicate k [1, 2]).flatten := by
  constructor
  Â· intro h
    cases m with
    | nil => simp at h1
    | cons a t =>
      have ht : âˆ€ x âˆˆ t, x = 1 âˆ¨ x = 2 := fun x hx => hm x (List.mem_cons_of_mem _ hx)
      rw [Gpre] at h
      rcases hm a List.mem_cons_self with rfl | rfl
      Â· have hg := (Gpre_mod _ 1 (by norm_num) t).1 h.2
        simp [List.count_cons] at h1 h2
        rw [â† Gpre_exact k t ht hg (by omega) (by omega)]
      Â· have hg := (Gpre_mod _ 2 (by norm_num) t).1 h.2
        have := (Gpre_bounds t ht).2 hg
        simp [List.count_cons] at h1 h2
        omega
  Â· rintro rfl
    rw [Gpre]
    exact âŸ¨by norm_num, (Gpre_mod _ _ (by norm_num) _).1 (Gpre_pat k)âŸ©

lemma Gpre_cnt (k : â„•) :
    ((List.range (3 * k + 1)).map (fun i : â„• => ((i : â„¤) + 1) % 3)).count 1 = k + 1 âˆ§
    ((List.range (3 * k + 1)).map (fun i : â„• => ((i : â„¤) + 1) % 3)).count 2 = k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have e : 3 * (k + 1) + 1 = 3 * k + 1 + 1 + 1 + 1 := by ring
    rw [e, List.range_succ, List.range_succ, List.range_succ]
    have e1 : (((3 * k + 1 : â„•) : â„¤) + 1) % 3 = 2 := by push_cast; omega
    have e2 : (((3 * k + 1 + 1 : â„•) : â„¤) + 1) % 3 = 0 := by push_cast; omega
    have e3 : (((3 * k + 1 + 1 + 1 : â„•) : â„¤) + 1) % 3 = 1 := by push_cast; omega
    simp only [List.map_append, List.map_cons, List.map_nil, List.count_append, e1, e2, e3,
      ih.1, ih.2]
    simp

lemma good_list_iff_pattern (k : â„•) (l : List â„¤)
    (hl : l âˆˆ ((List.range (3 * k + 1)).map (fun i : â„• => (i : â„¤) + 1)).permutations) :
    (List.range l.length).all (fun j => (l.take (j + 1)).sum % 3 != 0) = true â†”
      (Option.map (Â· % 3) l.head? â‰  some 0 âˆ§
        (l.map (Â· % 3)).filter (Â· != 0) = 1 :: (List.replicate k [1, 2]).flatten) := by
  have hp := List.mem_permutations.1 hl
  have hlen : l.length = 3 * k + 1 := by simp [hp.length_eq]
  have h1 : (List.range l.length).all (fun j => (l.take (j + 1)).sum % 3 != 0) = true
      â†” Gpre 0 l := by
    rw [â† Gpre_take l 0, List.all_eq_true]
    simp only [List.mem_range, bne_iff_ne, zero_add]
  have hr : âˆ€ x âˆˆ l.map (Â· % 3), x = 0 âˆ¨ x = 1 âˆ¨ x = 2 := by
    intro x hx
    obtain âŸ¨y, -, rflâŸ© := List.mem_map.1 hx
    omega
  have hc1 : ((l.map (Â· % 3)).filter (Â· != 0)).count 1 = k + 1 := by
    rw [List.count_filter (by decide), (hp.map _).count_eq, List.map_map]
    exact (Gpre_cnt k).1
  have hc2 : ((l.map (Â· % 3)).filter (Â· != 0)).count 2 = k := by
    rw [List.count_filter (by decide), (hp.map _).count_eq, List.map_map]
    exact (Gpre_cnt k).2
  have hrl : (l.map (Â· % 3)).length = 3 * k + 1 := by rw [List.length_map, hlen]
  rw [h1, Gpre_congr l 0 0 rfl, â† List.head?_map]
  generalize l.map (Â· % 3) = r at *
  cases r with
  | nil => simp at hrl
  | cons a t =>
    have ht : âˆ€ x âˆˆ t, x = 0 âˆ¨ x = 1 âˆ¨ x = 2 := fun x hx => hr x (List.mem_cons_of_mem _ hx)
    rw [List.head?_cons]
    by_cases h : a = 0
    Â· subst h
      simp [Gpre]
    Â· have key : Gpre 0 (a :: t) â†” Gpre 0 ((a :: t).filter (Â· != 0)) := by
        rw [List.filter_cons_of_pos (by simpa using h), Gpre, Gpre]
        exact and_congr_right (fun h' => Gpre_filter t ht _ h')
      have hm : âˆ€ x âˆˆ (a :: t).filter (Â· != 0), x = 1 âˆ¨ x = 2 := by
        intro x hx
        rw [List.mem_filter] at hx
        have h0 : x â‰  0 := by simpa using hx.2
        rcases hr x hx.1 with h' | h' | h'
        Â· exact absurd h' h0
        Â· exact Or.inl h'
        Â· exact Or.inr h'
      rw [key, Gpre_final k _ hm hc1 hc2]
      simp [h]

def resF (s : Finset â„¤) : List â„¤ â†’ Finset (List â„¤)
  | [] => if s = âˆ… then {[]} else âˆ…
  | b :: r => (s.filter (fun x => x % 3 = b)).biUnion (fun x => (resF (s.erase x) r).image (x :: Â·))

lemma mem_resF (r : List â„¤) : âˆ€ (s : Finset â„¤) (l : List â„¤),
    l âˆˆ resF s r â†” l.Nodup âˆ§ l.toFinset = s âˆ§ l.map (Â· % 3) = r := by
  induction r with
  | nil =>
    intro s l
    simp only [resF]
    split_ifs with h
    Â· subst h
      simp only [Finset.mem_singleton, List.map_eq_nil_iff]
      constructor
      Â· rintro rfl; simp
      Â· exact fun h => h.2.2
    Â· simp only [Finset.notMem_empty, false_iff, List.map_eq_nil_iff]
      rintro âŸ¨-, h2, rflâŸ©
      exact h (by simpa using h2.symm)
  | cons b r ih =>
    intro s l
    simp only [resF, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, ih]
    constructor
    Â· rintro âŸ¨x, âŸ¨hx, hxbâŸ©, l', âŸ¨h1, h2, h3âŸ©, rflâŸ©
      have hxl : x âˆ‰ l' := by
        intro h
        have : x âˆˆ l'.toFinset := List.mem_toFinset.2 h
        rw [h2] at this
        simp at this
      refine âŸ¨List.nodup_cons.2 âŸ¨hxl, h1âŸ©, ?_, by simp [hxb, h3]âŸ©
      rw [List.toFinset_cons, h2, Finset.insert_erase hx]
    Â· rintro âŸ¨h1, h2, h3âŸ©
      cases l with
      | nil => simp at h3
      | cons x l' =>
        rw [List.map_cons, List.cons.injEq] at h3
        rw [List.nodup_cons] at h1
        rw [List.toFinset_cons] at h2
        refine âŸ¨x, âŸ¨by rw [â† h2]; simp, h3.1âŸ©, l', âŸ¨h1.2, ?_, h3.2âŸ©, rflâŸ©
        rw [â† h2, Finset.erase_insert (by simpa using h1.1)]

lemma card_resF (T : Finset â„¤) (r : List â„¤) : âˆ€ (s : Finset â„¤), (âˆ€ b âˆˆ r, b âˆˆ T) â†’
    (âˆ€ b : â„¤, (s.filter (fun x => x % 3 = b)).card = r.count b) â†’
    (resF s r).card = âˆ b âˆˆ T, (r.count b)! := by
  induction r with
  | nil =>
    intro s _ h
    have : s = âˆ… := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have := h (x % 3)
      rw [List.count_nil, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
      exact this hx rfl
    simp [resF, this]
  | cons b r ih =>
    intro s hT h
    rw [resF, Finset.card_biUnion]
    Â· have : âˆ€ x âˆˆ s.filter (fun x => x % 3 = b),
          ((resF (s.erase x) r).image (x :: Â·)).card = âˆ b' âˆˆ T, (r.count b')! := by
        intro x hx
        rw [Finset.card_image_of_injective _ (List.cons_injective)]
        apply ih _ (fun c hc => hT c (List.mem_cons_of_mem _ hc))
        intro b'
        rw [Finset.filter_erase]
        rw [Finset.mem_filter] at hx
        have hb' := h b'
        rw [List.count_cons] at hb'
        by_cases hbb : b = b'
        Â· subst hbb
          rw [Finset.card_erase_of_mem (Finset.mem_filter.2 hx), hb']
          simp
        Â· rw [Finset.erase_eq_of_notMem, hb']
          Â· simp [hbb]
          Â· simp only [Finset.mem_filter, not_and]
            intro _ h'
            exact hbb (hx.2.symm.trans h')
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, h b]
      have hb : b âˆˆ T := hT b List.mem_cons_self
      rw [â† Finset.mul_prod_erase T _ hb, â† Finset.mul_prod_erase T (fun b' => ((b :: r).count b')!) hb]
      have e : âˆ x âˆˆ T.erase b, ((b :: r).count x)! = âˆ x âˆˆ T.erase b, (r.count x)! := by
        apply Finset.prod_congr rfl
        intro y hy
        rw [List.count_cons_of_ne (Finset.ne_of_mem_erase hy).symm]
      rw [e, List.count_cons_self, Nat.factorial_succ, mul_assoc]
    Â· intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro l hl hl'
      simp only [Finset.mem_image] at hl hl'
      obtain âŸ¨a, _, rflâŸ© := hl
      obtain âŸ¨a', _, ha'âŸ© := hl'
      exact hxy (List.cons.inj ha').1.symm

def patG : â„• â†’ List â„¤ â†’ Finset (List â„¤)
  | 0, t => {t}
  | z+1, [] => {List.replicate (z+1) 0}
  | z+1, a :: t => (patG z (a :: t)).image (0 :: Â·) âˆª (patG (z+1) t).image (a :: Â·)

lemma mem_patG (z : â„•) (t : List â„¤) (ht : âˆ€ a âˆˆ t, a â‰  0) (r : List â„¤) :
    r âˆˆ patG z t â†” r.count 0 = z âˆ§ r.filter (Â· != 0) = t := by
  induction z, t using patG.induct generalizing r with
  | case1 t =>
    rw [patG, Finset.mem_singleton]
    constructor
    Â· rintro rfl
      refine âŸ¨List.count_eq_zero.2 (fun h => ht 0 h rfl), ?_âŸ©
      rw [List.filter_eq_self]
      intro a ha; simpa using ht a ha
    Â· rintro âŸ¨h1, h2âŸ©
      rw [â† h2, eq_comm, List.filter_eq_self]
      intro a ha
      have := List.count_eq_zero.1 h1
      simp only [bne_iff_ne, ne_eq]
      rintro rfl; exact this ha
  | case2 z =>
    rw [patG, Finset.mem_singleton]
    constructor
    Â· rintro rfl
      simp
    Â· rintro âŸ¨h1, h2âŸ©
      have h0 : âˆ€ b âˆˆ r, b = 0 := by
        intro b hb
        by_contra hne
        have : b âˆˆ r.filter (Â· != 0) := List.mem_filter.2 âŸ¨hb, by simpa using hneâŸ©
        rw [h2] at this; simp at this
      have hr : r = List.replicate r.length 0 := List.eq_replicate_iff.2 âŸ¨rfl, h0âŸ©
      rw [hr, List.count_replicate_self] at h1
      rw [hr, h1]
  | case3 z a t ih1 ih2 =>
    have ha : a â‰  0 := ht a List.mem_cons_self
    have ht' : âˆ€ b âˆˆ t, b â‰  0 := fun b hb => ht b (List.mem_cons_of_mem _ hb)
    simp only [patG, Finset.mem_union, Finset.mem_image, ih1 ht, ih2 ht']
    cases r with
    | nil => simp
    | cons x r =>
      by_cases hx : x = 0
      Â· subst hx
        simp [ha, ha.symm]
      Â· simp only [List.cons.injEq, List.count_cons_of_ne hx, List.filter_cons, bne_iff_ne, ne_eq, hx, not_false_iff, if_true]
        constructor
        Â· rintro (âŸ¨l, _, h0, _âŸ© | âŸ¨l, âŸ¨h1, h2âŸ©, rfl, rflâŸ©)
          Â· exact absurd h0.symm hx
          Â· exact âŸ¨h1, rfl, h2âŸ©
        Â· rintro âŸ¨h1, rfl, h2âŸ©
          exact Or.inr âŸ¨r, âŸ¨h1, h2âŸ©, rfl, rflâŸ©

lemma card_patG (z : â„•) (t : List â„¤) (ht : âˆ€ a âˆˆ t, a â‰  0) :
    (patG z t).card = (z + t.length).choose z := by
  induction z, t using patG.induct with
  | case1 t => simp [patG]
  | case2 z => simp [patG]
  | case3 z a t ih1 ih2 =>
    have ha : a â‰  0 := ht a List.mem_cons_self
    have ht' : âˆ€ b âˆˆ t, b â‰  0 := fun b hb => ht b (List.mem_cons_of_mem _ hb)
    rw [patG, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ List.cons_injective, Finset.card_image_of_injective _ List.cons_injective, ih1 ht, ih2 ht']
    Â· simp only [List.length_cons]
      have e1 : z + 1 + (t.length + 1) = (z + (t.length + 1)) + 1 := by omega
      have e2 : z + 1 + t.length = z + (t.length + 1) := by omega
      rw [e1, e2, Nat.choose_succ_succ']
    Â· rw [Finset.disjoint_left]
      intro l hl hl'
      simp only [Finset.mem_image] at hl hl'
      obtain âŸ¨p, _, rflâŸ© := hl
      obtain âŸ¨q, _, hqâŸ© := hl'
      exact ha (List.cons.inj hq).1

lemma resL (k : â„•) (b : â„¤) :
    (((List.range (3 * k + 1)).map (fun i : â„• => (i : â„¤) + 1)).map (Â· % 3)).count b
      = if b = 0 then k else if b = 1 then k+1 else if b = 2 then k else 0 := by
  induction k with
  | zero =>
    rw [show ((List.range (3 * 0 + 1)).map (fun i : â„• => (i : â„¤) + 1)).map (Â· % 3) = [1] by decide]
    simp only [List.count_singleton, beq_iff_eq]
    split_ifs <;> omega
  | succ n ih =>
    have e : 3 * (n+1) + 1 = 3 * n + 1 + 1 + 1 + 1 := by ring
    rw [e, List.range_succ, List.range_succ, List.range_succ]
    simp only [List.map_append, List.count_append, ih, List.map_cons, List.map_nil]
    have h1 : (((3 * n + 1 : â„•) : â„¤) + 1) % 3 = 2 := by push_cast; omega
    have h2 : (((3 * n + 1 + 1 : â„•) : â„¤) + 1) % 3 = 0 := by push_cast; omega
    have h3 : (((3 * n + 1 + 1 + 1: â„•) : â„¤) + 1) % 3 = 1 := by push_cast; omega
    rw [h1, h2, h3]
    simp only [List.count_singleton, beq_iff_eq]
    split_ifs <;> omega

lemma countT (k : â„•) (b : â„¤) : ((List.replicate k [(1:â„¤), 2]).flatten).count b
    = if b = 1 then k else if b = 2 then k else 0 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.count_append, ih]
    simp only [List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega

lemma list_count_eq (k : â„•) :
    ((List.range (3 * k + 1)).map (fun i : â„• => (i : â„¤) + 1)).permutations.countP
        (fun l => (List.range l.length).all (fun j => (l.take (j + 1)).sum % 3 != 0)) =
      (3 * k).descFactorial k * k ! * (k + 1)! := by
  have hpat := good_list_iff_pattern k
  have hres := resL k
  generalize hL : (List.range (3 * k + 1)).map (fun i : â„• => (i : â„¤) + 1) = L at *
  have hnd : L.Nodup := by
    rw [â† hL]
    exact List.nodup_range.map (fun a b h => by simpa using h)
  have hT := countT k
  have hlen : ((List.replicate k [(1:â„¤), 2]).flatten).length = 2 * k := by
    simp [List.length_flatten, mul_comm]
  generalize hR : (List.replicate k [(1:â„¤), 2]).flatten = R at *
  have hR0 : âˆ€ a âˆˆ R, a â‰  0 := by
    intro a ha h
    subst h
    have := hT 0
    rw [if_neg (by norm_num), if_neg (by norm_num)] at this
    exact List.count_eq_zero.1 this ha
  have hcnt : âˆ€ r âˆˆ (patG k R).image (fun t => (1 : â„¤) :: t), âˆ€ b : â„¤,
      r.count b = if b = 0 then k else if b = 1 then k+1 else if b = 2 then k else 0 := by
    intro r hr b
    obtain âŸ¨r', hr', rflâŸ© := Finset.mem_image.1 hr
    obtain âŸ¨h1, h2âŸ© := (mem_patG k R hR0 r').1 hr'
    by_cases hb : b = 0
    Â· subst hb
      rw [List.count_cons_of_ne (by norm_num), h1, if_pos rfl]
    Â· have : r'.count b = R.count b := by
        rw [â† h2, List.count_filter (by simpa using hb)]
      rw [List.count_cons, this, hT b]
      simp only [beq_iff_eq]
      split_ifs <;> omega
  have hiff : âˆ€ l : List â„¤, l.Perm L â†’
      ((List.range l.length).all (fun j => (l.take (j + 1)).sum % 3 != 0) = true â†”
        l.map (Â· % 3) âˆˆ (patG k R).image (fun t => (1 : â„¤) :: t)) := by
    intro l hl
    rw [hpat l (List.mem_permutations.2 hl), â† List.head?_map]
    have h0 : (l.map (Â· % 3)).count 0 = k := by
      rw [(hl.map _).count_eq, hres 0, if_pos rfl]
    generalize l.map (Â· % 3) = r at *
    constructor
    Â· rintro âŸ¨ha, hbâŸ©
      cases r with
      | nil => simp at hb
      | cons x r' =>
        have hx : x â‰  0 := by
          rintro rfl
          exact ha rfl
        rw [List.filter_cons_of_pos (by simpa using hx), List.cons.injEq] at hb
        obtain âŸ¨rfl, hbâŸ© := hb
        rw [List.count_cons_of_ne hx] at h0
        exact Finset.mem_image.2 âŸ¨r', (mem_patG k R hR0 r').2 âŸ¨h0, hbâŸ©, rflâŸ©
    Â· intro h
      obtain âŸ¨r', hr', rflâŸ© := Finset.mem_image.1 h
      obtain âŸ¨h1, h2âŸ© := (mem_patG k R hR0 r').1 hr'
      refine âŸ¨by simp, ?_âŸ©
      rw [List.filter_cons_of_pos (by simp), h2]
  have hset : (L.permutations.filter
      (fun l => (List.range l.length).all (fun j => (l.take (j + 1)).sum % 3 != 0))).toFinset
      = ((patG k R).image (fun t => (1 : â„¤) :: t)).biUnion (resF L.toFinset) := by
    ext l
    simp only [List.mem_toFinset, List.mem_filter, List.mem_permutations, Finset.mem_biUnion, mem_resF]
    constructor
    Â· rintro âŸ¨h1, h2âŸ©
      exact âŸ¨_, (hiff l h1).1 h2, h1.nodup_iff.2 hnd, List.toFinset_eq_of_perm _ _ h1, rflâŸ©
    Â· rintro âŸ¨r, hr, h1, h2, rflâŸ©
      have hp : l.Perm L := (List.perm_ext_iff_of_nodup h1 hnd).2
        (fun a => by rw [â† List.mem_toFinset, h2, List.mem_toFinset])
      exact âŸ¨hp, (hiff l hp).2 hrâŸ©
  rw [List.countP_eq_length_filter,
    â† List.toFinset_card_of_nodup ((List.nodup_permutations L hnd).filter _), hset,
    Finset.card_biUnion]
  Â· have hfib : âˆ€ r âˆˆ (patG k R).image (fun t => (1 : â„¤) :: t),
        (resF L.toFinset r).card = k ! * ((k + 1)! * k !) := by
      intro r hr
      have hc := hcnt r hr
      rw [card_resF {0, 1, 2} r]
      Â· rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
          hc 0, hc 1, hc 2]
        norm_num
      Â· intro b hb
        have h1 := List.count_pos_iff.2 hb
        rw [hc b] at h1
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hne
        push_neg at hne
        simp [hne.1, hne.2.1, hne.2.2] at h1
      Â· intro b
        rw [hc b, â† hres b]
        have e : L.toFinset.filter (fun x => x % 3 = b)
            = (L.filter (fun x => decide (x % 3 = b))).toFinset := by
          ext x
          simp
        rw [e, List.toFinset_card_of_nodup (hnd.filter _),
          List.count, List.countP_map, List.countP_eq_length_filter]
        exact congrArg List.length (List.filter_congr (fun x _ => by
          rw [Bool.eq_iff_iff]; simp))
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
      Finset.card_image_of_injective _ List.cons_injective, card_patG k R hR0, hlen,
      show k + 2 * k = 3 * k by ring, Nat.descFactorial_eq_factorial_mul_choose]
    ring
  Â· intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl hl'
    exact hxy (((mem_resF x _ l).1 hl).2.2.symm.trans ((mem_resF y _ l).1 hl').2.2)

lemma arith_identity (k : â„•) :
    (((3 * k).descFactorial k * k ! * (k + 1)! : â„•) : â„š) =
      (((3 * k + 1)! : â„•) : â„š) * putnam_2007_a3_solution k := by
  have h : (2*k)! * (3*k).descFactorial k = (3*k)! := by
    have := Nat.factorial_mul_descFactorial (show k â‰¤ 3*k by omega)
    rwa [show 3*k - k = 2*k by omega] at this
  have h2 : ((2*k)! : â„š) â‰  0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h3 : (3*(k:â„š)+1) â‰  0 := by positivity
  simp only [putnam_2007_a3_solution]
  rw [Nat.factorial_succ (3*k), â† h, mul_div_assoc', eq_div_iff (mul_ne_zero h3 h2)]
  push_cast
  ring

theorem putnam_2007_a3
    (k : â„•)
    (kpos : k > 0)
    (perms : Set (Fin (3 * k + 1) â†’ â„¤))
    (goodperms : Set (Fin (3 * k + 1) â†’ â„¤))
    (hgoodperms : goodperms = {f âˆˆ perms | Â¬âˆƒ j : Fin (3 * k + 1), 3 âˆ£ âˆ‘ i : Fin (3 * k + 1), ite (i â‰¤ j) (f i) 0})
    (hperms : perms = {f : Fin (3 * k + 1) â†’ â„¤ | âˆ€ y âˆˆ Icc 1 (3 * k + 1), âˆƒ! x : Fin (3 * k + 1), f x = y})
    : (goodperms.ncard = perms.ncard * (putnam_2007_a3_solution k)) := by
  rw [good_ncard_eq_list_count k perms goodperms hgoodperms hperms,
    perms_ncard_eq k perms hperms, list_count_eq k]
  exact arith_identity k

#print axioms putnam_2007_a3
