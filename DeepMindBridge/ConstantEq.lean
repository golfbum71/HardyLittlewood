/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import DeepMindBridge.ConstantPos

/-!
# The two constants are the same number

Formal Conjectures writes the Hardy–Littlewood constant as
$$
  C_P = 2^k \prod_{\substack{q\ \text{prime} \\ q \ge 3}}
    \frac{1 - \frac{w(q; m)}{q}}{\left(1 - \frac{1}{q}\right)^{k+1}},
$$
while this repository (`RNS.hardyLittlewoodConstant`) takes the product over **all** primes,
with the factor $q^k (q - w)/(q - 1)^{k+1}$ at each prime, including the prime 2.

In plain words: the two agree because the factor at the prime 2 is exactly $2^k$. When all the
offsets are even, they all sit in one residue class modulo 2 ($w = 1$), and the factor becomes
$2^k \cdot (2 - 1)/(2 - 1)^{k+1} = 2^k$. Formal Conjectures simply pulled that factor out in
front. At every other prime the two factors are the same fraction
(`factor_eq_one_add`, `DeepMindBridge/ConstantPos.lean`).

Roadmap (`constant_eq`):
1. With all offsets even, the factor at 2 is $2^k$ (`singularSeriesFactor_two`).
2. Split the product over all primes into the prime 2 and the rest
   (`Multipliable.tprod_mul_tprod_compl`).
3. "The rest" is the primes other than 2; relabel them as the primes `q ≥ 3`
   (`primesNeTwoEquiv`, `Equiv.tprod_eq`).
4. Match the factors one by one (`factor_eq_one_add`).
-/

namespace HardyLittlewood

/-- The prime 2, as a member of `Nat.Primes`. -/
def primeTwo : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- **Step.** If every offset is even, all offsets leave remainder 0 on division by 2, so they
fill exactly one residue class modulo 2: `w(T, 2) = 1`. -/
theorem w_two_eq_one {k : ℕ} (m : Fin k.succ → ℕ) (h0 : m 0 = 0)
    (heven : ∀ i ≠ 0, Even (m i)) : RNS.w (offsetSet m) 2 = 1 := by
  -- The set of remainders mod 2 is exactly `{0}`.
  have himg : (offsetSet m).image (fun t => t % 2) = {0} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    constructor
    · -- `0` is there: it is the remainder of `m 0 = 0`.
      rw [Finset.mem_image]
      refine ⟨m 0, ?_, ?_⟩
      · simp [offsetSet]
      · simp [h0]
    · -- Every remainder is `0`, because every offset is even.
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      simp only [offsetSet, Finset.mem_image, Finset.mem_univ, true_and] at ht
      obtain ⟨i, rfl⟩ := ht
      by_cases hi : i = 0
      · -- the first offset is `0`
        subst hi
        simp [h0]
      · -- the others are even by hypothesis
        exact Nat.even_iff.mp (heven i hi)
  -- So `w` counts one remainder.
  unfold RNS.w
  rw [himg, Finset.card_singleton]

/-- **Step.** With all offsets even, this repository's factor at the prime 2 is `2^k`:
$$
  \frac{2^k (2 - 1)}{(2 - 1)^{k+1}} = 2^k.
$$ -/
theorem singularSeriesFactor_two {k : ℕ} (m : Fin k.succ → ℕ) (h0 : m 0 = 0)
    (heven : ∀ i ≠ 0, Even (m i)) (hinj : Function.Injective m) :
    RNS.singularSeriesFactor (offsetSet m) 2 = 2 ^ k := by
  unfold RNS.singularSeriesFactor
  -- `w = 1` and the offset set has `k + 1` members.
  rw [w_two_eq_one m h0 heven, offsetSet_card hinj, Nat.add_sub_cancel]
  -- What is left is `2^k × (2 - 1) / (2 - 1)^(k+1) = 2^k`.
  norm_num

/-- **Step (relabelling).** The primes other than 2 are the same thing as the primes that are at
least 3: a prime that is not 2 is at least 3, and a prime at least 3 is not 2. This is the
bookkeeping that lets one product be rewritten as the other. -/
def primesNeTwoEquiv :
    { q : ℕ // q.Prime ∧ 3 ≤ q } ≃ ↥(({primeTwo} : Set Nat.Primes)ᶜ) where
  toFun q := ⟨(⟨q.1, q.2.1⟩ : Nat.Primes), by
    -- A prime that is at least 3 is not 2.
    intro h
    have h2 := congrArg Subtype.val (Set.mem_singleton_iff.mp h)
    simp only [primeTwo] at h2
    have := q.2.2
    omega⟩
  invFun p := ⟨p.1.1, p.1.2, by
    -- A prime that is not 2 is at least 3 (it is at least 2, and not equal to 2).
    have hne : p.1 ≠ primeTwo := Set.mem_compl_singleton_iff.mp p.2
    have hne' : p.1.1 ≠ 2 := by
      intro h
      apply hne
      exact Subtype.ext h
    have h2 := p.1.2.two_le
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Key.** For a tuple of pairwise different even offsets starting with `m 0 = 0`, Formal
Conjectures' constant equals this repository's constant for the offset set:
$$
  2^k \prod_{q \ge 3} \frac{1 - \frac{w(q;m)}{q}}{\left(1 - \frac1q\right)^{k+1}}
  \;=\; \prod_{p\ \text{prime}} \frac{p^k (p - w(T,p))}{(p - 1)^{k+1}}
  \;=\; \texttt{RNS.hardyLittlewoodConstant}\ T.
$$
No admissibility is needed for this identity. -/
theorem constant_eq {k : ℕ} (m : Fin k.succ → ℕ) (h0 : m 0 = 0)
    (heven : ∀ i ≠ 0, Even (m i)) (hinj : Function.Injective m) :
    2 ^ k * ∏' (q : { q : ℕ // q.Prime ∧ 3 ≤ q}),
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ
      = RNS.hardyLittlewoodConstant (offsetSet m) := by
  set T := offsetSet m with hTdef
  have hk : 1 ≤ T.card := by rw [hTdef, offsetSet_card hinj]; omega
  -- The factor of this repository's product, as a function on the primes.
  set F : Nat.Primes → ℝ := fun p => RNS.singularSeriesFactor T p with hF
  set s : Set Nat.Primes := {primeTwo} with hs
  -- The one-prime part can be multiplied out (it is a finite product).
  have hms : Multipliable (F ∘ (↑) : s → ℝ) := (Set.finite_singleton primeTwo).multipliable F
  -- The rest can be multiplied out too: its factors are `1 + δ` with `∑ |δ|` finite.
  have hmsc : Multipliable (F ∘ (↑) : ↥sᶜ → ℝ) := by
    have hsum : Summable fun p : ↥sᶜ => ‖RNS.singularSeriesDelta T p.1‖ :=
      (RNS.singularSeriesDeltaSummable T hk).comp_injective Subtype.coe_injective
    have hM := multipliable_one_add_of_summable hsum
    have heq : (F ∘ (↑) : ↥sᶜ → ℝ) = fun p => 1 + RNS.singularSeriesDelta T p.1 := by
      funext p
      exact RNS.singularSeriesFactorEqOneAdd T p.1
    rw [heq]
    exact hM
  -- Split the product over all primes into "the prime 2" times "the other primes".
  have hsplit := Multipliable.tprod_mul_tprod_compl hms hmsc
  -- The prime-2 part is `2^k`.
  have htwo : (∏' x : s, F x) = 2 ^ k := by
    change (∏' x : ({primeTwo} : Set Nat.Primes), F x) = 2 ^ k
    rw [tprod_singleton primeTwo F]
    exact singularSeriesFactor_two m h0 heven hinj
  -- The other-primes part is Formal Conjectures' product, after relabelling.
  have hrest : (∏' x : ↥sᶜ, F x)
      = ∏' (q : { q : ℕ // q.Prime ∧ 3 ≤ q}),
          (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ := by
    rw [← Equiv.tprod_eq primesNeTwoEquiv (fun x : ↥sᶜ => F x)]
    apply tprod_congr
    intro q
    -- Factor by factor: the same fraction, written two ways.
    rw [factor_eq_one_add hinj q.2.1]
    exact RNS.singularSeriesFactorEqOneAdd T q.1
  -- Put the pieces together.
  calc 2 ^ k * ∏' (q : { q : ℕ // q.Prime ∧ 3 ≤ q}),
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ
      = (∏' x : s, F x) * ∏' x : ↥sᶜ, F x := by rw [htwo, hrest]
    _ = ∏' p, F p := hsplit
    _ = RNS.hardyLittlewoodConstant T := rfl

end HardyLittlewood
