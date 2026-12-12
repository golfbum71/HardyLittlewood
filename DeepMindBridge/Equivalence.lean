/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import DeepMindBridge.ConstantEq
import DeepMindBridge.Counting
import DeepMindBridge.LogIntegral

/-!
# Formal Conjectures' statement and this repository's statement say the same thing

**What is proved here (unconditionally):** for a tuple $(m_0, \dots, m_k)$ with $m_0 = 0$, the
other $m_i$ even, all $m_i$ different, and missing at least one residue class modulo every prime,
$$
  \texttt{FirstHardyLittlewoodConjectureFor}\ m
  \iff
  \texttt{RNS.hardyLittlewoodConjecture}\ T,
$$
where $T = \{m_0, \dots, m_k\}$ (`firstHardyLittlewoodConjectureFor_iff`).

Neither side is proved: the conjecture is open. What is proved is that the two formal statements
are the same claim, so a proof (or disproof) of either one gives the other.

The two statements differ in three ways, and each has its own file:

| | Formal Conjectures | this repository | why they match |
|---|---|---|---|
| constant | $2^k \prod_{q \ge 3}$ | $\prod_{\text{all } p}$ | the factor at 2 is $2^k$ (`ConstantEq.lean`) |
| count | $p \le n$, admissible constellations | $p < N$, all $p + t$ prime | `N = n + 1` (`Counting.lean`) |
| main term | $\int_2^n dt/\log^{k+1} t$ | $N/\log^{k+1} N$ | ratio tends to 1 (`LogIntegral.lean`) |

Roadmap of the assembly below. Write `A(N)` for this repository's count, `G(N)` for the constant
times the integral up to `N`, and `H(N)` for the constant times `N / log^{k+1} N`.
* Formal Conjectures says `A(n + 1) ~ G(n)`. This repository says `A(N) ~ H(N)`.
* `G(n + 1) ~ G(n)` (`logInt_succ_isEquivalent`), so `A(n + 1) ~ G(n)` is the same as
  `A(n + 1) ~ G(n + 1)`;
* moving every index by one changes nothing (`isEquivalent_succ_iff`), so that is the same as
  `A(N) ~ G(N)`;
* and `G ~ H` (`logInt_natCast_isEquivalent`), so that is the same as `A(N) ~ H(N)`.
-/

open Filter Asymptotics

namespace HardyLittlewood

/-- **Step.** Moving every index by one does not change "asymptotically equal":
`u(n + 1) ~ v(n + 1)` exactly when `u(n) ~ v(n)`. -/
theorem isEquivalent_succ_iff (u v : ℕ → ℝ) :
    ((fun n => u (n + 1)) ~[atTop] fun n => v (n + 1)) ↔ u ~[atTop] v := by
  constructor
  · intro h
    -- Look at index `n - 1` instead of `n`;
    have h' := h.comp_tendsto (tendsto_sub_atTop_nat 1)
    -- from `n = 1` on, `(n - 1) + 1 = n`, so that is `u ~ v`.
    have hev : ∀ᶠ n in atTop, n - 1 + 1 = n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      omega
    have hu : (fun n => u (n + 1)) ∘ (fun n => n - 1) =ᶠ[atTop] u := by
      filter_upwards [hev] with n hn
      simp only [Function.comp_apply, hn]
    have hv : (fun n => v (n + 1)) ∘ (fun n => n - 1) =ᶠ[atTop] v := by
      filter_upwards [hev] with n hn
      simp only [Function.comp_apply, hn]
    exact (h'.congr_left hu).congr_right hv
  · intro h
    -- Look at index `n + 1` instead of `n`.
    exact h.comp_tendsto (tendsto_add_atTop_nat 1)

/-- **The two statements are equivalent.** For a tuple with `m 0 = 0`, the other offsets even,
all offsets different, and missing a residue class modulo every prime, Formal Conjectures'
`FirstHardyLittlewoodConjectureFor m` holds exactly when this repository's
`RNS.hardyLittlewoodConjecture` holds for the offset set.

This is an equivalence between two statements of an **open** conjecture; it does not prove
either one. -/
theorem firstHardyLittlewoodConjectureFor_iff {k : ℕ} (m : Fin k.succ → ℕ) (h0 : m 0 = 0)
    (heven : ∀ i ≠ 0, Even (m i)) (hinj : Function.Injective m)
    (hadm : ∀ q : ℕ, q.Prime → ¬ (fun i => (m i : ZMod q)).Surjective) :
    FirstHardyLittlewoodConjectureFor m ↔
      RNS.hardyLittlewoodConjecture (offsetSet m) (is_admissible_offsetSet m hadm) := by
  -- Names for the pieces.
  set T := offsetSet m with hTdef
  set C := RNS.hardyLittlewoodConstant T with hCdef
  have hcard : T.card = k + 1 := offsetSet_card hinj
  -- `A`: this repository's count. `G`: constant × integral. `H`: constant × `N / log^(k+1) N`.
  set A : ℕ → ℝ := fun N => (RNS.actualTupleCount T N : ℝ) with hA
  set G : ℕ → ℝ := fun N => C * logInt (k + 1) N with hG
  set H : ℕ → ℝ := fun N => C * ((N : ℝ) / Real.log N ^ (k + 1)) with hH
  -- Formal Conjectures' statement, with its `let`s written out, is `A(n + 1) ~ G(n)`.
  have hFC : FirstHardyLittlewoodConjectureFor m ↔ (fun n => A (n + 1)) ~[atTop] G := by
    -- Its count is `A(n + 1)` (`Counting.lean`) and its constant is `C` (`ConstantEq.lean`).
    have hcount : (fun n : ℕ => (Nat.primeTupleCounting m n : ℝ)) = fun n => A (n + 1) := by
      funext n
      simp only [hA]
      rw [primeTupleCounting_eq m h0 heven hinj hadm n]
    have hconst := constant_eq m h0 heven hinj
    -- Under the tuple's hypotheses, the statement is just its conclusion, `lets` written out.
    have hstmt : FirstHardyLittlewoodConjectureFor m ↔
        ((fun n : ℕ => (Nat.primeTupleCounting m n : ℝ)) ~[atTop]
          fun n : ℕ => (2 ^ k * ∏' (q : { q : ℕ // q.Prime ∧ 3 ≤ q}),
            (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ) *
              ∫ t in (2 : ℝ)..n, 1 / t.log ^ k.succ) :=
      ⟨fun hconj => hconj h0 heven hinj, fun hasymp _ _ _ => hasymp⟩
    rw [hstmt, hcount, hconst]
    -- What is left: the integral is `logInt`, by definition, so both sides are the same.
    exact Iff.rfl
  -- This repository's statement is `A(N) ~ H(N)`.
  have hRNS : RNS.hardyLittlewoodConjecture T (is_admissible_offsetSet m hadm) ↔
      A ~[atTop] H := by
    unfold RNS.hardyLittlewoodConjecture RNS.hardyLittlewoodMainTerm
    rw [hcard]
    have heq : (fun N : ℕ => RNS.hardyLittlewoodConstant T * (N : ℝ) / Real.log N ^ (k + 1))
        = H := by
      funext N
      simp only [hH, hCdef]
      ring
    rw [heq]
    try rfl
  -- `G(n + 1) ~ G(n)`: the extra piece of integral does not matter.
  have hGsucc : (fun n => G (n + 1)) ~[atTop] G := by
    have h := (IsEquivalent.refl (u := fun _ : ℕ => C)).mul (logInt_succ_isEquivalent (k + 1))
    refine h.congr_left ?_ |>.congr_right ?_ <;>
      exact Eventually.of_forall (fun n => by simp [hG])
  -- `G ~ H`: the integral grows like `N / log^(k+1) N`.
  have hGH : G ~[atTop] H := by
    have h := (IsEquivalent.refl (u := fun _ : ℕ => C)).mul (logInt_natCast_isEquivalent k)
    refine h.congr_left ?_ |>.congr_right ?_ <;>
      exact Eventually.of_forall (fun n => by simp [hG, hH])
  -- Chain the steps (see the roadmap in the module docstring).
  rw [hFC, hRNS]
  constructor
  · intro h
    -- `A(n + 1) ~ G(n) ~ G(n + 1)`, so `A ~ G ~ H`.
    have h1 : (fun n => A (n + 1)) ~[atTop] fun n => G (n + 1) := h.trans hGsucc.symm
    exact ((isEquivalent_succ_iff A G).mp h1).trans hGH
  · intro h
    -- `A ~ H ~ G`, so `A(n + 1) ~ G(n + 1) ~ G(n)`.
    have h1 : A ~[atTop] G := h.trans hGH.symm
    exact ((isEquivalent_succ_iff A G).mpr h1).trans hGsucc

end HardyLittlewood
