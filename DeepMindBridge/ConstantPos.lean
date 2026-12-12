/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import DeepMindBridge.Residues

/-!
# The Hardy–Littlewood constant of Formal Conjectures is positive

Formal Conjectures' first Hardy–Littlewood conjecture (`FirstHardyLittlewoodConjectureFor`,
copied in `DeepMindBridge/Statement.lean`) uses the constant
$$
  C_P = 2^k \prod_{\substack{q\ \text{prime} \\ q \ge 3}}
    \frac{1 - \frac{w(q; m)}{q}}{\left(1 - \frac{1}{q}\right)^{k+1}}.
$$
This file proves `constant_pos`: **for pairwise different offsets that miss a residue on every
prime wheel, $C_P > 0$.**

Without this the conjecture would say little: if the product were 0, the conjecture would only
claim that the count is eventually 0.

Roadmap:

1. Each factor of the product is this repository's singular-series factor
   `RNS.singularSeriesFactor`, written as `1 + δ(q)` (`factor_eq_one_add`).
2. Each factor is positive (admissibility, through `DeepMindBridge/Residues.lean`), and the
   `δ(q)` add up to a finite total (`RNS.singularSeriesDeltaSummable`, the `O(1/q²)` estimate).
3. A product of positive factors `1 + δ(i)` whose `|δ(i)|` add up to a finite total is positive
   (`tprod_one_add_pos`, a general fact proved here for any index set).

The product here runs over the primes from 3 on, while this repository's constant runs over all
primes; step 3 is proved for any index set, so no splitting off of the prime 2 is needed.
-/

open Filter

namespace HardyLittlewood

/-- **Routine.** A finite product of factors `1 + δ(i)`, each positive, with `∑ |δ(i)| ≤ 1`,
is at least `1 - ∑ |δ(i)|` (proved by adding one factor at a time). -/
private theorem prod_one_add_ge_sub {ι : Type*} [DecidableEq ι] (δ : ι → ℝ)
    (hpos : ∀ i, 0 < 1 + δ i) (s : Finset ι) (hbound : ∑ i ∈ s, |δ i| ≤ 1) :
    1 - ∑ i ∈ s, |δ i| ≤ ∏ i ∈ s, (1 + δ i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert p s hp ih =>
    -- Split off the new factor `1 + δ(p)`.
    rw [Finset.sum_insert hp] at hbound ⊢
    rw [Finset.prod_insert hp]
    have hab : (0:ℝ) ≤ |δ p| := abs_nonneg _
    have hs_le : ∑ q ∈ s, |δ q| ≤ 1 := by linarith
    have hsum_nonneg : (0:ℝ) ≤ ∑ q ∈ s, |δ q| :=
      Finset.sum_nonneg (fun q _ => abs_nonneg (δ q))
    -- The old product is at least `1 - ∑ |δ|` over the old indices,
    have ihP := ih hs_le
    have h1 : (0:ℝ) ≤ 1 + δ p := le_of_lt (hpos p)
    have hfac_nonneg : (0:ℝ) ≤ 1 - ∑ q ∈ s, |δ q| := by linarith
    -- and `δ(p) ≥ -|δ(p)|`; multiply and compare.
    have hle : -|δ p| ≤ δ p := neg_abs_le (δ p)
    have hmul1 : -|δ p| * (1 - ∑ q ∈ s, |δ q|) ≤ δ p * (1 - ∑ q ∈ s, |δ q|) :=
      mul_le_mul_of_nonneg_right hle hfac_nonneg
    have hmul2 : (1 + δ p) * (1 - ∑ q ∈ s, |δ q|) ≤ (1 + δ p) * ∏ q ∈ s, (1 + δ q) :=
      mul_le_mul_of_nonneg_left ihP h1
    nlinarith [hmul1, hmul2, mul_nonneg hab hsum_nonneg]

/-- **Key.** For any index set: if every factor `1 + δ(i)` is positive and the `|δ(i)|` add up
to a finite total, the infinite product `∏ (1 + δ(i))` is positive.

Roadmap: choose finitely many indices `S₀` outside which the `|δ|` add up to less than 1/2.
Every finite product containing `S₀` is then at least (the product over `S₀`) × 1/2, a fixed
positive number `m`; the infinite product is the limit of those finite products, so it is at
least `m`. (This is the argument of `RNS.hardyLittlewoodConstantPos`, with the primes replaced
by any index set.) -/
theorem tprod_one_add_pos {ι : Type*} (δ : ι → ℝ) (hpos : ∀ i, 0 < 1 + δ i)
    (hsum : Summable fun i => ‖δ i‖) : 0 < ∏' i, (1 + δ i) := by
  classical
  -- Finitely many indices `S₀` carry all but 1/2 of the total of the `|δ|`.
  obtain ⟨S₀, hS₀⟩ := summable_iff_vanishing_norm.mp hsum (1/2 : ℝ) (by norm_num)
  have hS₀tail : ∀ t : Finset ι, Disjoint t S₀ → ∑ i ∈ t, |δ i| < 1/2 := by
    intro t htdisj
    have h := hS₀ t htdisj
    have heq : ∑ i ∈ t, ‖δ i‖ = ∑ i ∈ t, |δ i| := by simp [Real.norm_eq_abs]
    rw [heq] at h
    rwa [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg (δ i)))] at h
  -- The product over `S₀` is a positive number `B`; we will show the infinite product is at
  -- least `B / 2`.
  set B := ∏ i ∈ S₀, (1 + δ i) with hBdef
  have hB_pos : 0 < B := Finset.prod_pos (fun i _ => hpos i)
  set m : ℝ := B / 2 with hmdef
  have hm_pos : 0 < m := by positivity
  -- The infinite product exists, and is the limit of the finite products.
  have hHP : HasProd (fun i => 1 + δ i) (∏' i, (1 + δ i)) :=
    (multipliable_one_add_of_summable hsum).hasProd
  have hTendsto : Tendsto (fun s : Finset ι => ∏ i ∈ s, (1 + δ i))
      atTop (nhds (∏' i, (1 + δ i))) := by
    unfold HasProd SummationFilter.unconditional at hHP
    exact hHP
  -- Every finite product over a set containing `S₀` is at least `B / 2`:
  have hev : ∀ᶠ s : Finset ι in atTop, m ≤ ∏ i ∈ s, (1 + δ i) := by
    rw [Filter.eventually_atTop]
    refine ⟨S₀, fun s hs => ?_⟩
    -- split it into the part over `S₀` and the rest,
    have hsplit : s = S₀ ∪ (s \ S₀) := (Finset.union_sdiff_of_subset hs).symm
    have hdisjoint : Disjoint S₀ (s \ S₀) := Finset.disjoint_sdiff
    rw [hsplit, Finset.prod_union hdisjoint]
    -- the rest has `∑ |δ| < 1/2`, so its product is at least `1 - 1/2 = 1/2`.
    have htail_disj : Disjoint (s \ S₀) S₀ := hdisjoint.symm
    have htail_lt := hS₀tail (s \ S₀) htail_disj
    have htail_le : ∑ i ∈ s \ S₀, |δ i| ≤ 1 := by linarith
    have htail_bound := prod_one_add_ge_sub δ hpos (s \ S₀) htail_le
    have hhalf : (1:ℝ)/2 ≤ ∏ i ∈ s \ S₀, (1 + δ i) := by linarith
    calc B / 2 = B * (1/2) := by ring
      _ ≤ B * (∏ i ∈ s \ S₀, (1 + δ i)) := by
          apply mul_le_mul_of_nonneg_left hhalf (le_of_lt hB_pos)
      _ = (∏ i ∈ S₀, (1 + δ i)) * ∏ i ∈ s \ S₀, (1 + δ i) := by rw [hBdef]
  -- So the limit is at least `B / 2 > 0`.
  have hge : m ≤ ∏' i, (1 + δ i) := ge_of_tendsto hTendsto hev
  linarith [hm_pos, hge]

/-- **Step.** For a prime `q`, the factor of Formal Conjectures' constant equals this
repository's singular-series factor for the offset set, written as `1 + δ(q)`:
$$
  \frac{1 - w/q}{(1 - 1/q)^{k+1}} = \frac{q^k (q - w)}{(q - 1)^{k+1}}.
$$
Both sides are the same fraction; only the way it is written differs. -/
theorem factor_eq_one_add {k : ℕ} {m : Fin k.succ → ℕ} (hinj : Function.Injective m)
    {q : ℕ} (hq : q.Prime) :
    (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / (q : ℝ)) ^ k.succ
      = 1 + RNS.singularSeriesDelta (offsetSet m) q := by
  -- The right side is `RNS.singularSeriesFactor`, by definition of `δ`.
  rw [← RNS.singularSeriesFactorEqOneAdd]
  unfold RNS.singularSeriesFactor
  -- Same residue count, and the offset set has `k + 1` members.
  rw [← numResidues_eq_w m hq.pos, offsetSet_card hinj, Nat.add_sub_cancel]
  try simp only [Nat.succ_eq_add_one]
  -- Clear the fractions (`q ≠ 0` and `q - 1 ≠ 0`).
  have hpR_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.pos.ne'
  have hp2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hpm1_ne : (q : ℝ) - 1 ≠ 0 := by linarith
  have hbase : (1 - 1 / (q : ℝ)) = ((q : ℝ) - 1) / q := by field_simp
  rw [hbase, div_pow]
  have hppow_ne : (q : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hpR_ne
  have hpm1pow_ne : ((q : ℝ) - 1) ^ (k + 1) ≠ 0 := pow_ne_zero _ hpm1_ne
  field_simp
  ring

/-- **The constant of the first Hardy–Littlewood conjecture is positive.** For a tuple
$(m_0, \dots, m_k)$ of pairwise different offsets that misses at least one residue class modulo
every prime,
$$
  0 < 2^k \prod_{\substack{q\ \text{prime} \\ q \ge 3}}
    \frac{1 - \frac{w(q; m)}{q}}{\left(1 - \frac{1}{q}\right)^{k+1}}.
$$
The right side is, word for word, the constant `C` of `FirstHardyLittlewoodConjectureFor m`.

Roadmap: rewrite each factor as `1 + δ(q)` (`factor_eq_one_add`); each is positive
(`RNS.singularSeriesFactorPos`, admissibility from `is_admissible_offsetSet`); the `|δ(q)|` over
the primes from 3 on are part of the summable family over all primes
(`RNS.singularSeriesDeltaSummable`); so the product is positive (`tprod_one_add_pos`), and so is
`2^k` times it. -/
theorem constant_pos {k : ℕ} (m : Fin k.succ → ℕ) (hinj : Function.Injective m)
    (hadm : ∀ q : ℕ, q.Prime → ¬ (fun i => (m i : ZMod q)).Surjective) :
    0 < 2 ^ k * ∏' (q : { q : ℕ // q.Prime ∧ 3 ≤ q}),
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ := by
  -- The offset set has at least one member and is admissible.
  have hk : 1 ≤ (offsetSet m).card := by rw [offsetSet_card hinj]; omega
  have hT := is_admissible_offsetSet m hadm
  -- Every factor `1 + δ(q)` is positive.
  have hpos : ∀ q : { q : ℕ // q.Prime ∧ 3 ≤ q},
      0 < 1 + RNS.singularSeriesDelta (offsetSet m) q.1 := by
    intro q
    rw [← RNS.singularSeriesFactorEqOneAdd]
    exact RNS.singularSeriesFactorPos _ hT q.1 q.2.1
  -- The `|δ(q)|`, for the primes from 3 on, add up to a finite total: they are part of the
  -- summable family over all primes (sending each `q` to the prime `q` loses nothing).
  have hsum : Summable fun q : { q : ℕ // q.Prime ∧ 3 ≤ q} =>
      ‖RNS.singularSeriesDelta (offsetSet m) q.1‖ :=
    (RNS.singularSeriesDeltaSummable _ hk).comp_injective
      (i := fun q : { q : ℕ // q.Prime ∧ 3 ≤ q} => (⟨q.1, q.2.1⟩ : Nat.Primes))
      (by
        intro a b hab
        -- Two subtype elements sent to the same prime have the same value.
        have h := congrArg Subtype.val hab
        exact Subtype.ext h)
  -- So the product written with `1 + δ(q)` is positive, and so is `2^k` times it.
  have hprod : 0 < 2 ^ k * ∏' (q : { q : ℕ // q.Prime ∧ 3 ≤ q}),
      (1 + RNS.singularSeriesDelta (offsetSet m) q.1) :=
    mul_pos (by positivity) (tprod_one_add_pos _ hpos hsum)
  -- It is the same product as Formal Conjectures' constant, factor by factor.
  calc (0 : ℝ) < 2 ^ k * ∏' (q : { q : ℕ // q.Prime ∧ 3 ≤ q}),
        (1 + RNS.singularSeriesDelta (offsetSet m) q.1) := hprod
    _ = 2 ^ k * ∏' (q : { q : ℕ // q.Prime ∧ 3 ≤ q}),
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ := by
      congr 1
      exact tprod_congr (fun q => (factor_eq_one_add hinj q.2.1).symm)

end HardyLittlewood
