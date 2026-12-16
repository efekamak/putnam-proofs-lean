import Mathlib

open Set Filter Topology Real

-- The answer below is PutnamBench's reference answer, given to the prover.
noncomputable abbrev putnam_1985_a3_solution : â„ â†’ â„ := fun d â†¦ exp d - 1
/--
Let $d$ be a real number. For each integer $m \geq 0$, define a sequence $\{a_m(j)\}$, $j=0,1,2,\dots$ by the condition
\begin{align*}
a_m(0) &= d/2^m, \\
a_m(j+1) &= (a_m(j))^2 + 2a_m(j), \qquad j \geq 0.
\end{align*}
Evaluate $\lim_{n \to \infty} a_n(n)$.
-/
lemma closed_form
    (d : â„)
    (a : â„• â†’ â„• â†’ â„)
    (ha0 : âˆ€ m : â„•, a m 0 = d / 2 ^ m)
    (ha : âˆ€ m : â„•, âˆ€ j : â„•, a m (j + 1) = (a m j) ^ 2 + 2 * a m j) :
    âˆ€ m j : â„•, a m j + 1 = (1 + d / 2 ^ m) ^ (2 ^ j) := by
  intro m j
  induction j with
  | zero =>
    rw [ha0]
    simp
    ring
  | succ j ih =>
    rw [ha, pow_succ 2 j, pow_mul, â† ih]
    ring

lemma limit_pow_two (d : â„) :
    Tendsto (fun n : â„• â†¦ (1 + d / 2 ^ n) ^ (2 ^ n)) atTop (ğ“ (exp d)) := by
  have h := Real.tendsto_one_add_div_pow_exp d
  have h2 : Tendsto (fun n : â„• => 2 ^ n) atTop atTop := by
    first
      | exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:â„•) < 2)
      | exact tendsto_atTop_mono (fun n => (Nat.lt_two_pow_self).le) tendsto_id
  have h3 := h.comp h2
  refine h3.congr (fun n => ?_)
  simp [Function.comp_def]

theorem putnam_1985_a3
    (d : â„)
    (a : â„• â†’ â„• â†’ â„)
    (ha0 : âˆ€ m : â„•, a m 0 = d / 2 ^ m)
    (ha : âˆ€ m : â„•, âˆ€ j : â„•, a m (j + 1) = (a m j) ^ 2 + 2 * a m j)
    : Tendsto (fun n â†¦ a n n) atTop (ğ“ (putnam_1985_a3_solution d)) := by
  have hcf := closed_form d a ha0 ha
  have h2 : (fun n â†¦ a n n) = fun n : â„• â†¦ (1 + d / 2 ^ n) ^ (2 ^ n) - 1 := by
    funext n
    have := hcf n n
    linarith
  rw [h2]
  show Tendsto _ atTop (ğ“ (exp d - 1))
  exact (limit_pow_two d).sub_const 1

#print axioms putnam_1985_a3
