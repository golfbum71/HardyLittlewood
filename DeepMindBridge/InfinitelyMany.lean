/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import DeepMindBridge.ConstantPos

/-!
# The first Hardy–Littlewood conjecture gives infinitely many prime constellations

This file proves `infinite_of_firstHardyLittlewoodConjectureFor`: **if Formal Conjectures' first
Hardy–Littlewood conjecture (`FirstHardyLittlewoodConjectureFor m`, copied in
`DeepMindBridge/Statement.lean`) holds for an admissible tuple `m` with `m 0 = 0`, even and
pairwise different offsets, then there are infinitely many admissible prime constellations
`(p, p + m_1, …, p + m_k)`.**

This is a conditional result: the conjecture itself is open, and is a hypothesis here.

Roadmap:

1. The integral $\int_2^n dt / \log^{k+1} t$ grows without bound (`integral_tendsto_atTop`): on
   $[2, n]$ the integrand is at least $1 / \log^{k+1} n$, so the integral is at least
   $(n - 2) / \log^{k+1} n$, at least half of $n / \log^{k+1} n$ once $n \ge 4$.
2. The constant $C_P$ is positive (`constant_pos`, in `DeepMindBridge/ConstantPos.lean`), so the
   predicted count $C_P \int_2^n$ grows without bound.
3. A count asymptotically equal to it grows without bound too.
4. If there were only finitely many constellations, the count would stay below their number.
-/

open Filter Asymptotics

namespace HardyLittlewood

/-- **Routine.** `x / (log x)^j` grows without bound as `x` grows (logarithms grow more slowly
than `x`). The same proof as in `Challenge.lean`. -/
private theorem tendsto_div_log_pow_atTop (j : ℕ) :
    Tendsto (fun x : ℝ => x / (Real.log x) ^ j) atTop atTop := by
  -- `(log x)^j / x` tends to 0,
  have hz : Tendsto (fun x : ℝ => Real.log x ^ j / x) atTop (nhds 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 j one_ne_zero
    simpa using h
  -- and is positive from `x > 1` on,
  have hpos : ∀ᶠ x : ℝ in atTop, Real.log x ^ j / x ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hlog : 0 < Real.log x := Real.log_pos hx
    have hxpos : 0 < x := lt_trans one_pos hx
    exact Set.mem_Ioi.mpr (by positivity)
  -- so it tends to 0 from above, and its reciprocal `x / (log x)^j` tends to infinity.
  have hnW : Tendsto (fun x : ℝ => Real.log x ^ j / x) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, hpos⟩
  have hinv := tendsto_inv_nhdsGT_zero.comp hnW
  have heq : ((fun y : ℝ => y⁻¹) ∘ fun x : ℝ => Real.log x ^ j / x)
      = fun x : ℝ => x / Real.log x ^ j := by
    funext x; rw [Function.comp_apply, inv_div]
  rwa [heq] at hinv

/-- **Step.** For `n ≥ 4`, the integral $\int_2^n dt / \log^j t$ is at least half of
$n / \log^j n$.

Why: on $[2, n]$ we have $\log t \le \log n$, so the integrand is at least $1/\log^j n$; the
interval has length $n - 2 \ge n/2$. -/
theorem half_div_log_pow_le_integral (j : ℕ) {n : ℝ} (hn : 4 ≤ n) :
    1 / 2 * (n / Real.log n ^ j) ≤ ∫ t in (2 : ℝ)..n, 1 / Real.log t ^ j := by
  have h2n : (2 : ℝ) ≤ n := by linarith
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hlognj : 0 < Real.log n ^ j := pow_pos hlogn j
  -- The integrand is continuous on `[2, n]` (there `log t > 0`), so it can be integrated.
  have hcont : ContinuousOn (fun t : ℝ => 1 / Real.log t ^ j) (Set.uIcc 2 n) := by
    rw [Set.uIcc_of_le h2n]
    refine ContinuousOn.div continuousOn_const ((Real.continuousOn_log.mono ?_).pow j) ?_
    · intro t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact (by linarith [ht.1] : (0 : ℝ) < t).ne'
    · intro t ht
      exact pow_ne_zero _ (Real.log_pos (by linarith [ht.1])).ne'
  -- Compare with the constant `1 / log^j n` on `[2, n]`.
  have hmono : (∫ _ in (2 : ℝ)..n, 1 / Real.log n ^ j)
      ≤ ∫ t in (2 : ℝ)..n, 1 / Real.log t ^ j := by
    apply intervalIntegral.integral_mono_on h2n intervalIntegrable_const
      (hcont.intervalIntegrable)
    intro t ht
    -- `log t ≤ log n` (with `log t > 0`), so `1 / log^j n ≤ 1 / log^j t`.
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hle : Real.log t ^ j ≤ Real.log n ^ j :=
      pow_le_pow_left₀ hlogt.le (Real.log_le_log htpos ht.2) j
    exact one_div_le_one_div_of_le (pow_pos hlogt j) hle
  -- The constant integrates to `(n - 2) / log^j n`, at least `(n / 2) / log^j n`.
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hhalf : 1 / 2 * (n / Real.log n ^ j) ≤ (n - 2) * (1 / Real.log n ^ j) := by
    rw [show 1 / 2 * (n / Real.log n ^ j) = (n / 2) * (1 / Real.log n ^ j) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- **Step.** The integral $\int_2^n dt / \log^j t$ grows without bound as the whole number `n`
grows: it is at least half of $n / \log^j n$ (previous lemma), which grows without bound. -/
theorem integral_tendsto_atTop (j : ℕ) :
    Tendsto (fun n : ℕ => ∫ t in (2 : ℝ)..n, 1 / Real.log t ^ j) atTop atTop := by
  -- Half of `n / log^j n` grows without bound,
  have hlow : Tendsto (fun n : ℕ => 1 / 2 * ((n : ℝ) / Real.log n ^ j)) atTop atTop :=
    ((tendsto_div_log_pow_atTop j).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num)
  -- and from `n = 4` on the integral is at least that.
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_ge_atTop 4] with n hn
  exact half_div_log_pow_le_integral j (by exact_mod_cast hn)

/-- **The first Hardy–Littlewood conjecture gives infinitely many prime constellations.**
Let $(m_0, \dots, m_k)$ be pairwise different, with $m_0 = 0$ and $m_i$ even for $i \ne 0$, and
suppose that modulo every prime the $m_i$ miss at least one residue class. If
`FirstHardyLittlewoodConjectureFor m` holds, then there are infinitely many $p$ for which
$(p, p + m_1, \dots, p + m_k)$ is an admissible prime constellation.

Roadmap: the predicted count $C_P \int_2^n dt / \log^{k+1} t$ grows without bound (the constant
is positive, the integral grows without bound); the actual count is asymptotically equal to it,
so it grows without bound too; but with only finitely many constellations the count would
never pass their number. -/
theorem infinite_of_firstHardyLittlewoodConjectureFor {k : ℕ} (m : Fin k.succ → ℕ)
    (h0 : m 0 = 0) (heven : ∀ i ≠ 0, Even (m i)) (hinj : Function.Injective m)
    (hadm : ∀ q : ℕ, q.Prime → ¬ (fun i => (m i : ZMod q)).Surjective)
    (h : FirstHardyLittlewoodConjectureFor m) :
    {p : ℕ | IsAdmissiblePrimeConstellation m p}.Infinite := by
  -- The conjecture's conclusion, with its `let`s written out.
  have hasymp : (fun n : ℕ => (Nat.primeTupleCounting m n : ℝ)) ~[atTop]
      fun n : ℕ => (2 ^ k * ∏' (q : { q : ℕ // q.Prime ∧ 3 ≤ q}),
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ) *
          ∫ t in (2 : ℝ)..n, 1 / t.log ^ k.succ :=
    h h0 heven hinj
  -- The constant is positive (`DeepMindBridge/ConstantPos.lean`),
  have hC := constant_pos m hinj hadm
  -- so the predicted count grows without bound,
  have hpred := (integral_tendsto_atTop k.succ).const_mul_atTop hC
  -- and so does the actual count, which is asymptotically equal to it.
  have hcount : Tendsto (fun n : ℕ => (Nat.primeTupleCounting m n : ℝ)) atTop atTop :=
    hasymp.tendsto_atTop_iff.mpr hpred
  -- Suppose there were only finitely many constellations.
  by_contra hinf
  have hfin : {p : ℕ | IsAdmissiblePrimeConstellation m p}.Finite := Set.not_infinite.mp hinf
  -- Then the count never passes their number,
  have hbound : ∀ n, Nat.primeTupleCounting m n ≤ hfin.toFinset.card := by
    intro n
    classical
    unfold Nat.primeTupleCounting
    convert Nat.count_le_card hfin n.succ
  -- but it grows without bound: at some `n` it is at least their number plus one.
  obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp hcount ((hfin.toFinset.card : ℝ) + 1)).exists
  have hn' : (Nat.primeTupleCounting m n : ℝ) ≤ hfin.toFinset.card := by
    exact_mod_cast hbound n
  linarith

/-- **Corollary.** Under the same hypotheses there are infinitely many prime constellations
$(p, p + m_1, \dots, p + m_k)$ (an admissible prime constellation is in particular a prime
constellation). -/
theorem infinite_primeConstellations_of_firstHardyLittlewoodConjectureFor {k : ℕ}
    (m : Fin k.succ → ℕ) (h0 : m 0 = 0) (heven : ∀ i ≠ 0, Even (m i))
    (hinj : Function.Injective m)
    (hadm : ∀ q : ℕ, q.Prime → ¬ (fun i => (m i : ZMod q)).Surjective)
    (h : FirstHardyLittlewoodConjectureFor m) :
    {p : ℕ | IsPrimeConstellation m p}.Infinite :=
  (infinite_of_firstHardyLittlewoodConjectureFor m h0 heven hinj hadm h).mono
    (fun _ hp => hp.1)

end HardyLittlewood
