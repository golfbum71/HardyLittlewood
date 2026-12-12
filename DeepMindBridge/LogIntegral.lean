/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import DeepMindBridge.InfinitelyMany

/-!
# The integral $\int_2^x dt/\log^K t$ grows like $x/\log^K x$

Formal Conjectures writes the predicted count with the integral
$$
  \mathrm{L}_K(x) = \int_2^x \frac{dt}{\log^K t},
$$
while this repository writes it with $x / \log^K x$. This file proves that the two are
asymptotically equal (`logInt_isEquivalent`): their ratio tends to 1. That is what makes the two
statements of the conjecture say the same thing (`DeepMindBridge/Equivalence.lean`).

Roadmap:

* **From below** (`sub_two_mul_le_logInt`): on $[2, x]$ the integrand is at least
  $1/\log^K x$, so $\mathrm{L}_K(x) \ge (x - 2)/\log^K x$; the ratio is at least $1 - 2/x$.
* **From above** (`logInt_le`): the function $t / \log^K t$ has derivative
  $1/\log^K t - K/\log^{K+1} t$ (`hasDerivAt_div_log_pow`). Once $\log t \ge K/\delta$ that
  derivative is at least $(1 - \delta)/\log^K t$. So past the point $a = e^{K/\delta}$ the
  integral grows at most $1/(1-\delta)$ times as fast as $t/\log^K t$:
  $\mathrm{L}_K(x) \le \mathrm{L}_K(a) + \frac{1}{1-\delta}\cdot\frac{x}{\log^K x}$.
  The ratio is then at most $\mathrm{L}_K(a)\log^K x / x + 1/(1-\delta)$, and the first part
  tends to 0.
* Since $\delta$ can be as small as we like, the ratio tends to 1.

We write $K = J + 1$ (Formal Conjectures' exponent is $k + 1$, at least 1).
-/

open Filter Asymptotics MeasureTheory

namespace HardyLittlewood

/-- The integral $\int_2^x dt / \log^K t$. Formal Conjectures' statement uses exactly this
integral with $K = k + 1$ (written there as `∫ t in (2)..n, 1 / t.log ^ k.succ`). -/
noncomputable def logInt (K : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ K

/-- **Routine.** For `a > 1`, the function `c / (log t)^K` is continuous on `[a, b]` (there
`log t > 0`). -/
theorem continuousOn_const_div_log_pow (c : ℝ) (K : ℕ) {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (fun t : ℝ => c / Real.log t ^ K) (Set.Icc a b) := by
  refine ContinuousOn.div continuousOn_const ((Real.continuousOn_log.mono ?_).pow K) ?_
  · -- `log` is continuous away from 0, and `[a, b]` stays away from 0.
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact (by linarith [ht.1] : (0 : ℝ) < t).ne'
  · -- The denominator is not 0 there.
    intro t ht
    exact pow_ne_zero _ (Real.log_pos (by linarith [ht.1])).ne'

/-- **Routine.** For `1 < a ≤ b`, the function `c / (log t)^K` can be integrated over `[a, b]`. -/
theorem intervalIntegrable_const_div_log_pow (c : ℝ) (K : ℕ) {a b : ℝ} (ha : 1 < a)
    (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => c / Real.log t ^ K) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact continuousOn_const_div_log_pow c K ha

/-- **Step (from below).** For `x ≥ 2`: $(x - 2)/\log^K x \le \mathrm{L}_K(x)$, because on
$[2, x]$ the integrand $1/\log^K t$ is at least $1/\log^K x$. -/
theorem sub_two_mul_le_logInt (K : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    (x - 2) * (1 / Real.log x ^ K) ≤ logInt K x := by
  unfold logInt
  -- Compare with the constant `1 / log^K x` on `[2, x]`.
  have hmono : (∫ _ in (2 : ℝ)..x, 1 / Real.log x ^ K)
      ≤ ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ K := by
    apply intervalIntegral.integral_mono_on hx intervalIntegrable_const
      (intervalIntegrable_const_div_log_pow 1 K (by norm_num) hx)
    intro t ht
    -- `0 < log t ≤ log x`, so `1 / log^K x ≤ 1 / log^K t`.
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hle : Real.log t ^ K ≤ Real.log x ^ K :=
      pow_le_pow_left₀ hlogt.le (Real.log_le_log htpos ht.2) K
    exact one_div_le_one_div_of_le (pow_pos hlogt K) hle
  -- The constant integrates to `(x - 2) / log^K x`.
  rwa [intervalIntegral.integral_const, smul_eq_mul] at hmono

/-- **Step.** For `t > 1`, the derivative of $t / \log^{J+1} t$ is
$1/\log^{J+1} t - (J+1)/\log^{J+2} t$ (quotient rule, with $(\log^{J+1} t)' = (J+1)\log^J t / t$). -/
theorem hasDerivAt_div_log_pow (J : ℕ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun y : ℝ => y / Real.log y ^ (J + 1))
      (1 / Real.log t ^ (J + 1) - (J + 1) / Real.log t ^ (J + 2)) t := by
  have ht0 : t ≠ 0 := (by linarith : (0 : ℝ) < t).ne'
  have hlog : 0 < Real.log t := Real.log_pos ht
  have hl0 : Real.log t ≠ 0 := hlog.ne'
  -- The derivative of `log^(J+1)`,
  have h1 : HasDerivAt (fun y : ℝ => Real.log y ^ (J + 1))
      ((J + 1 : ℕ) * Real.log t ^ (J + 1 - 1) * t⁻¹) t :=
    (Real.hasDerivAt_log ht0).fun_pow (J + 1)
  -- then the quotient rule for `y / log^(J+1) y`,
  have h2 := (hasDerivAt_id' t).fun_div h1 (pow_ne_zero _ hl0)
  -- and simplify the result to the claimed form.
  refine h2.congr_deriv ?_
  -- `(1 · L^(J+1) - t · (J+1) L^J / t) / L^(2J+2) = 1/L^(J+1) - (J+1)/L^(J+2)`, with `L = log t`.
  rw [Nat.add_sub_cancel]
  push_cast
  have hLJ : Real.log t ^ J ≠ 0 := pow_ne_zero _ hl0
  rw [div_sub_div _ _ (pow_ne_zero _ hl0) (pow_ne_zero _ hl0),
    div_eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hl0))
      (mul_ne_zero (pow_ne_zero _ hl0) (pow_ne_zero _ hl0))]
  field_simp
  ring

/-- **Step (from above).** Let `0 < δ < 1` and `a = e^{(J+1)/δ}`. For `x ≥ a`:
$$
  \mathrm{L}_{J+1}(x) \le \mathrm{L}_{J+1}(a) + \frac{1}{1-\delta}\cdot\frac{x}{\log^{J+1} x}.
$$
Roadmap: split the integral at `a`. Past `a`, `log t ≥ (J+1)/δ`, so the integrand is at most
`1/(1-δ)` times the derivative of `t / log^(J+1) t`; integrate that derivative (fundamental
theorem of calculus) and drop the negative term `-a / log^(J+1) a`. -/
theorem logInt_le (J : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {x : ℝ}
    (hx : Real.exp ((J + 1) / δ) ≤ x) :
    logInt (J + 1) x ≤ logInt (J + 1) (Real.exp ((J + 1) / δ)) +
      1 / (1 - δ) * (x / Real.log x ^ (J + 1)) := by
  set a := Real.exp ((J + 1) / δ) with ha
  have hK : (0 : ℝ) < J + 1 := by positivity
  have h1δ : 0 < 1 - δ := by linarith
  -- `a > e > 2`, since `(J+1)/δ > 1`.
  have hKδ : 1 < (J + 1 : ℝ) / δ := by
    rw [lt_div_iff₀ hδ0]
    have : (1 : ℝ) ≤ J + 1 := by have := (Nat.cast_nonneg J : (0 : ℝ) ≤ J); linarith
    linarith
  have ha2 : 2 < a := by
    have he : (2 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    exact he.trans (Real.exp_lt_exp.mpr hKδ)
  have ha1 : 1 < a := by linarith
  have hloga : Real.log a = (J + 1) / δ := Real.log_exp _
  have hx1 : 1 < x := by linarith
  -- Split `[2, x]` at `a`.
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_const_div_log_pow 1 (J + 1) (by norm_num) ha2.le)
    (intervalIntegrable_const_div_log_pow 1 (J + 1) ha1 hx)
  -- Past `a`, the integrand is at most `1/(1-δ)` times the derivative of `t / log^(J+1) t`.
  have hcmp : (∫ t in a..x, 1 / Real.log t ^ (J + 1))
      ≤ ∫ t in a..x, 1 / (1 - δ) *
          (1 / Real.log t ^ (J + 1) - (J + 1) / Real.log t ^ (J + 2)) := by
    apply intervalIntegral.integral_mono_on hx
      (intervalIntegrable_const_div_log_pow 1 (J + 1) ha1 hx)
    · -- the right side is continuous on `[a, x]`, so it can be integrated
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hx]
      exact continuousOn_const.mul ((continuousOn_const_div_log_pow 1 (J + 1) ha1).sub
        (continuousOn_const_div_log_pow (J + 1) (J + 2) ha1))
    · intro t ht
      -- On `[a, x]`: `L = log t ≥ (J+1)/δ`, so `(J+1)/L ≤ δ`.
      set L := Real.log t with hLdef
      have htpos : (0 : ℝ) < t := by linarith [ht.1]
      have hLa : (J + 1 : ℝ) / δ ≤ L := by
        rw [← hloga]
        exact Real.log_le_log (by linarith) ht.1
      have hL : 0 < L := lt_of_lt_of_le (by positivity) hLa
      have hr : (J + 1 : ℝ) / L ≤ δ := by
        rw [div_le_iff₀ hL]
        have := (div_le_iff₀ hδ0).mp hLa
        linarith
      -- Write `(J+1)/L^(J+2)` as `((J+1)/L) × (1/L^(J+1))`.
      have heq : (J + 1 : ℝ) / L ^ (J + 2) = (J + 1) / L * (1 / L ^ (J + 1)) := by
        field_simp
        ring
      rw [heq]
      have hg : 0 < 1 / L ^ (J + 1) := by positivity
      -- So the right side is `g × (1 - (J+1)/L) / (1 - δ)` with the last factor at least 1.
      have hfac : 1 ≤ (1 - (J + 1) / L) / (1 - δ) := by
        rw [le_div_iff₀ h1δ]
        linarith
      calc 1 / L ^ (J + 1) = 1 / L ^ (J + 1) * 1 := by ring
        _ ≤ 1 / L ^ (J + 1) * ((1 - (J + 1) / L) / (1 - δ)) :=
            mul_le_mul_of_nonneg_left hfac hg.le
        _ = 1 / (1 - δ) * (1 / L ^ (J + 1) - (J + 1) / L * (1 / L ^ (J + 1))) := by
            field_simp
  -- Integrate the derivative (fundamental theorem of calculus).
  have hftc : (∫ t in a..x, (1 / Real.log t ^ (J + 1) - (J + 1) / Real.log t ^ (J + 2)))
      = x / Real.log x ^ (J + 1) - a / Real.log a ^ (J + 1) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hx] at ht
      exact hasDerivAt_div_log_pow J (by linarith [ht.1])
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hx]
      exact (continuousOn_const_div_log_pow 1 (J + 1) ha1).sub
        (continuousOn_const_div_log_pow (J + 1) (J + 2) ha1)
  rw [intervalIntegral.integral_const_mul, hftc] at hcmp
  -- `a / log^(J+1) a ≥ 0`, so dropping it only makes the bound larger.
  have hMa : 0 ≤ a / Real.log a ^ (J + 1) := by
    have := Real.log_pos ha1
    positivity
  have hdrop : 1 / (1 - δ) * (x / Real.log x ^ (J + 1) - a / Real.log a ^ (J + 1))
      ≤ 1 / (1 - δ) * (x / Real.log x ^ (J + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- Put the two pieces together.
  unfold logInt
  rw [← hadj]
  linarith

/-- **Key.** $\int_2^x dt/\log^{J+1} t$ and $x/\log^{J+1} x$ are asymptotically equal as
`x → ∞`: their ratio tends to 1.

Roadmap: the ratio is at least `1 - 2/x` (`sub_two_mul_le_logInt`), which tends to 1. For any
`b > 1`, take `δ = (b - 1)/(2b)`, so that `1/(1 - δ) < b`; then the ratio is at most
`L(a) / (x/log^(J+1) x) + 1/(1 - δ)` (`logInt_le`), and the first part tends to 0, so the ratio
is eventually below `b`. -/
theorem logInt_isEquivalent (J : ℕ) :
    (fun x : ℝ => logInt (J + 1) x) ~[atTop] fun x : ℝ => x / Real.log x ^ (J + 1) := by
  apply isEquivalent_of_tendsto_one
  rw [tendsto_order]
  constructor
  · -- From below: eventually the ratio is above any `b < 1`.
    intro b hb
    have h1 : Tendsto (fun x : ℝ => 1 - 2 / x) atTop (nhds 1) := by
      have := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
    filter_upwards [(tendsto_order.1 h1).1 b hb, eventually_gt_atTop (2 : ℝ)] with x hxb hx2
    simp only [Pi.div_apply]
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    have hM : 0 < x / Real.log x ^ (J + 1) := by positivity
    rw [lt_div_iff₀ hM]
    -- `(1 - 2/x) × x / log^K x = (x - 2) × (1 / log^K x) ≤ L(x)`.
    have heq : (1 - 2 / x) * (x / Real.log x ^ (J + 1)) = (x - 2) * (1 / Real.log x ^ (J + 1)) := by
      field_simp
    have hlow := sub_two_mul_le_logInt (J + 1) hx2.le
    have hmul : b * (x / Real.log x ^ (J + 1)) < (1 - 2 / x) * (x / Real.log x ^ (J + 1)) :=
      mul_lt_mul_of_pos_right hxb hM
    linarith
  · -- From above: eventually the ratio is below any `b > 1`.
    intro b hb
    -- Choose `δ = (b - 1)/(2b)`; then `0 < δ < 1` and `1/(1 - δ) < b`.
    set δ : ℝ := (b - 1) / (2 * b) with hδ
    have hb0 : 0 < b := by linarith
    have hδ0 : 0 < δ := by rw [hδ]; apply div_pos <;> linarith
    have hδ1 : δ < 1 := by
      rw [hδ, div_lt_one (by linarith)]
      linarith
    have h1δ : 0 < 1 - δ := by linarith
    have hbδ : b * (1 - δ) = (b + 1) / 2 := by
      rw [hδ]
      field_simp
      ring
    have hcb : 1 / (1 - δ) < b := by
      rw [div_lt_iff₀ h1δ]
      linarith
    -- `L(a) / (x / log^K x)` tends to 0.
    set c := logInt (J + 1) (Real.exp ((J + 1) / δ)) with hc
    have hsmall : Tendsto (fun x : ℝ => c / (x / Real.log x ^ (J + 1))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_div_log_pow_atTop (J + 1))
    filter_upwards [eventually_ge_atTop (Real.exp ((J + 1) / δ)), eventually_gt_atTop (1 : ℝ),
      (tendsto_order.1 hsmall).2 (b - 1 / (1 - δ)) (by linarith)] with x hxa hx1 hxs
    simp only [Pi.div_apply]
    have hlog : 0 < Real.log x := Real.log_pos hx1
    have hM : 0 < x / Real.log x ^ (J + 1) := by
      have : (0 : ℝ) < x := by linarith
      positivity
    rw [div_lt_iff₀ hM]
    -- `L(x) ≤ c + (1/(1-δ)) M(x)` and `c < (b - 1/(1-δ)) M(x)`, so `L(x) < b M(x)`.
    have hup := logInt_le J hδ0 hδ1 hxa
    have h2 : c < b * (x / Real.log x ^ (J + 1)) - 1 / (1 - δ) * (x / Real.log x ^ (J + 1)) := by
      have := mul_lt_mul_of_pos_right hxs hM
      rwa [div_mul_cancel₀ _ hM.ne', sub_mul] at this
    linarith

/-- **Step.** The same along the whole numbers `n`. -/
theorem logInt_natCast_isEquivalent (J : ℕ) :
    (fun n : ℕ => logInt (J + 1) n) ~[atTop] fun n : ℕ => (n : ℝ) / Real.log n ^ (J + 1) :=
  (logInt_isEquivalent J).comp_tendsto tendsto_natCast_atTop_atTop

/-- **Step.** Moving the end point from `n` to `n + 1` does not change the integral's growth:
the extra piece $\int_n^{n+1}$ is between 0 and 1 (for `n ≥ 3` the integrand is at most 1),
while the integral itself grows without bound. -/
theorem logInt_succ_isEquivalent (K : ℕ) :
    (fun n : ℕ => logInt K ((n + 1 : ℕ) : ℝ)) ~[atTop] fun n : ℕ => logInt K n := by
  unfold IsEquivalent
  rw [isLittleO_iff]
  intro c hc
  -- The integral grows without bound (`DeepMindBridge/InfinitelyMany.lean`).
  have htend : Tendsto (fun n : ℕ => logInt K n) atTop atTop := integral_tendsto_atTop K
  filter_upwards [eventually_ge_atTop 3, htend.eventually_ge_atTop (1 / c)] with n hn3 hbig
  simp only [Pi.sub_apply]
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  -- The difference is the integral over `[n, n + 1]`,
  have hnn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hdiff : logInt K ((n + 1 : ℕ) : ℝ) - logInt K n
      = ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), 1 / Real.log t ^ K := by
    -- split `[2, n + 1]` at `n`
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (a := (2 : ℝ)) (b := (n : ℝ)) (c := ((n + 1 : ℕ) : ℝ))
      (intervalIntegrable_const_div_log_pow 1 K (by norm_num) (by linarith))
      (intervalIntegrable_const_div_log_pow 1 K (by linarith) hnn)
    unfold logInt
    linarith
  rw [hdiff]
  -- which is at least 0,
  have h0 : 0 ≤ ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), 1 / Real.log t ^ K := by
    apply intervalIntegral.integral_nonneg hnn
    intro u hu
    exact div_nonneg zero_le_one (pow_nonneg (Real.log_nonneg (by linarith [hu.1])) K)
  -- and at most 1: on `[n, n+1]` with `n ≥ 3 > e`, `log u ≥ 1`, so the integrand is at most 1.
  have h1 : (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), 1 / Real.log t ^ K) ≤ 1 := by
    have hm := intervalIntegral.integral_mono_on hnn
      (intervalIntegrable_const_div_log_pow 1 K (by linarith) hnn)
      (intervalIntegrable_const (c := (1 : ℝ)))
      (fun u hu => by
        have hu0 : (0 : ℝ) < u := by linarith [hu.1]
        have hlog1 : 1 ≤ Real.log u := by
          rw [Real.le_log_iff_exp_le hu0]
          have := Real.exp_one_lt_d9
          linarith [hu.1]
        have : 1 ≤ Real.log u ^ K := one_le_pow₀ hlog1
        rw [div_le_one (by linarith)]
        exact this)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    have hlen : ((n + 1 : ℕ) : ℝ) - n = 1 := by push_cast; ring
    rw [hlen] at hm
    linarith
  -- The integral up to `n` is at least `1/c`, so `1 ≤ c × (integral up to n)`.
  have hpos : 0 ≤ logInt K n := le_trans (by positivity) hbig
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg hpos]
  have : 1 ≤ c * logInt K n := by
    have := mul_le_mul_of_nonneg_left hbig hc.le
    rwa [mul_one_div_cancel hc.ne'] at this
  linarith

end HardyLittlewood
