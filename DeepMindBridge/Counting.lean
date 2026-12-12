/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import DeepMindBridge.Residues

/-!
# The two counts are the same number

Formal Conjectures counts the starting points `p ≤ n` of **admissible prime constellations**
(`Nat.primeTupleCounting m n`). This repository counts the `n < N` for which `n + t` is prime for
every offset `t` (`RNS.actualTupleCount T N`).

In plain words: for a tuple that is already admissible, with `m 0 = 0` and the other offsets
positive and even, "admissible prime constellation starting at `p`" just means "`p + m i` is prime
for every `i`". The extra conditions in Formal Conjectures' definition hold automatically:
* the offsets other than `m 0` are positive, because they are different from `m 0 = 0`;
* moving every offset by the same `p` does not change which residue classes are hit, only which
  class gets which label, so a tuple that misses a class modulo `q` still misses one after the
  move.
And "`p ≤ n`" is "`p < n + 1`". So the two counts agree with `N = n + 1` (`primeTupleCounting_eq`).
-/

namespace HardyLittlewood

/-- **Step.** Shifting every offset by the same `p` keeps "misses a residue class modulo `q`":
if the shifted residues `p + m i` hit every class modulo `q`, then so do the unshifted `m i`
(to hit the class `y`, use the `i` whose shifted residue is `y + p`). -/
theorem not_surjective_shift {k : ℕ} (m : Fin k.succ → ℕ) (p q : ℕ)
    (h : ¬ (fun i => (m i : ZMod q)).Surjective) :
    ¬ (fun i => (p + m i : ZMod q)).Surjective := by
  intro hsurj
  apply h
  intro y
  -- The shifted tuple hits `y + p` at some `i`,
  obtain ⟨i, hi⟩ := hsurj (y + p)
  -- and then the unshifted tuple hits `y` at the same `i`.
  refine ⟨i, ?_⟩
  simp only at hi ⊢
  try push_cast at hi
  linear_combination hi

/-- **Step.** For the tuples in the conjecture (first offset 0, others even, all different,
admissible), "`p` starts an admissible prime constellation" means exactly "`p + t` is prime for
every offset `t`". -/
theorem isAdmissiblePrimeConstellation_iff {k : ℕ} (m : Fin k.succ → ℕ) (h0 : m 0 = 0)
    (heven : ∀ i ≠ 0, Even (m i)) (hinj : Function.Injective m)
    (hadm : ∀ q : ℕ, q.Prime → ¬ (fun i => (m i : ZMod q)).Surjective) (p : ℕ) :
    IsAdmissiblePrimeConstellation m p ↔ ∀ t ∈ offsetSet m, (p + t).Prime := by
  constructor
  · -- One way: an admissible prime constellation has all `p + m i` prime.
    rintro ⟨⟨_, _, hprime⟩, _⟩ t ht
    simp only [offsetSet, Finset.mem_image, Finset.mem_univ, true_and] at ht
    obtain ⟨i, rfl⟩ := ht
    exact hprime i
  · -- Other way: all the extra conditions hold automatically.
    intro h
    refine ⟨⟨h0, fun i hi => ⟨?_, heven i hi⟩, fun i => h (m i) ?_⟩, ?_⟩
    · -- `m i` is positive: it is different from `m 0 = 0`.
      apply Nat.pos_of_ne_zero
      intro hzero
      exact hi (hinj (hzero.trans h0.symm))
    · -- `m i` is one of the offsets.
      simp [offsetSet]
    · -- Shifting by `p` keeps admissibility.
      intro q hq
      exact not_surjective_shift m p q (hadm q hq)

/-- **Key.** Formal Conjectures' count up to `n` equals this repository's count below `n + 1`:
$$
  \pi_P(n) = \#\{\, p \le n : p\ \text{starts an admissible prime constellation} \,\}
           = \#\{\, p < n + 1 : p + t\ \text{prime for every offset}\ t \,\}.
$$ -/
theorem primeTupleCounting_eq {k : ℕ} (m : Fin k.succ → ℕ) (h0 : m 0 = 0)
    (heven : ∀ i ≠ 0, Even (m i)) (hinj : Function.Injective m)
    (hadm : ∀ q : ℕ, q.Prime → ¬ (fun i => (m i : ZMod q)).Surjective) (n : ℕ) :
    Nat.primeTupleCounting m n = RNS.actualTupleCount (offsetSet m) (n + 1) := by
  classical
  unfold Nat.primeTupleCounting RNS.actualTupleCount
  -- A count of `p < n + 1` with a property is the size of the matching set.
  rw [Nat.count_eq_card_filter_range]
  -- The two properties are the same (previous step).
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right (fun _ => isAdmissiblePrimeConstellation_iff m h0 heven hinj hadm p)

end HardyLittlewood
