/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import DeepMindBridge.Statement
import MyProject.HardyLittlewood

/-!
# From a Formal Conjectures tuple to this repository's offset set

Formal Conjectures writes a tuple of offsets as a function `m : Fin (k + 1) → ℕ` and counts its
residues with `Nat.numResidues` (the size of a set of residues). This repository's singular
series (`MyProject/HardyLittlewood.lean`, namespace `RNS`) works with a finite set of offsets
`T : Finset ℕ` and counts its residues with `RNS.w T q` (the number of different remainders
on division by `q`).

This file is the translation, used by the other bridge files:

* `offsetSet m` is the set of the offsets `m 0, …, m k`;
* it has `k + 1` members when the offsets are different (`offsetSet_card`);
* `Nat.numResidues q m = RNS.w (offsetSet m) q` for every `q > 0` (`numResidues_eq_w`);
* if the offsets miss a residue on every prime wheel, the offset set is admissible in this
  repository's sense (`is_admissible_offsetSet`).

Nothing here is deep: it only says that "remainders on division by `q`" and "elements of
`ZMod q`" count the same thing.
-/

namespace HardyLittlewood

/-- **Routine.** The offsets of the tuple `m`, as a finite set of whole numbers. -/
def offsetSet {k : ℕ} (m : Fin k.succ → ℕ) : Finset ℕ :=
  Finset.univ.image m

/-- **Routine.** When the offsets are pairwise different, the offset set has `k + 1` members. -/
theorem offsetSet_card {k : ℕ} {m : Fin k.succ → ℕ} (hinj : Function.Injective m) :
    (offsetSet m).card = k + 1 := by
  unfold offsetSet
  -- Different offsets give different members, so the image has as many members as `Fin (k+1)`.
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- **Routine.** `Nat.numResidues` counts the residues as the size of a set; written as the
size of a finite set instead. -/
theorem numResidues_eq_card_image {k : ℕ} (m : Fin k.succ → ℕ) (q : ℕ) :
    Nat.numResidues q m = (Finset.univ.image (fun i => (m i : ZMod q))).card := by
  unfold Nat.numResidues
  -- The range of the residue map is the image of the whole of `Fin (k+1)`.
  rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]

/-- **Step.** For `q > 0`, Formal Conjectures' residue count `Nat.numResidues q m` equals this
repository's residue count `RNS.w (offsetSet m) q`.

Why: the residue of `m i` in `ZMod q` is the residue of its remainder `m i % q`, and different
remainders (all below `q`) are different residues. -/
theorem numResidues_eq_w {k : ℕ} (m : Fin k.succ → ℕ) {q : ℕ} (hq : 0 < q) :
    Nat.numResidues q m = RNS.w (offsetSet m) q := by
  rw [numResidues_eq_card_image]
  unfold RNS.w offsetSet
  -- Write the residues as the residues of the remainders.
  have himg : Finset.univ.image (fun i => (m i : ZMod q))
      = ((Finset.univ.image m).image (fun t => t % q)).image (fun n : ℕ => (n : ZMod q)) := by
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr (fun i _ => ?_)
    simp only [Function.comp_apply, ZMod.natCast_mod]
  rw [himg]
  -- Turning a remainder (a number below `q`) into a residue loses nothing.
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
  obtain ⟨x, _, rfl⟩ := ha
  obtain ⟨y, _, rfl⟩ := hb
  -- Compare the values: both remainders are below `q`, so each residue's value is the
  -- remainder itself.
  have hv := congrArg ZMod.val hab
  rwa [ZMod.val_cast_of_lt (Nat.mod_lt _ hq), ZMod.val_cast_of_lt (Nat.mod_lt _ hq)] at hv

/-- **Step.** If on every prime wheel `q` the offsets miss at least one residue (the
admissibility condition, in the form Formal Conjectures uses), the offset set is admissible in
this repository's sense: `RNS.w (offsetSet m) q < q` for every prime `q`. -/
theorem is_admissible_offsetSet {k : ℕ} (m : Fin k.succ → ℕ)
    (hadm : ∀ q : ℕ, q.Prime → ¬ (fun i => (m i : ZMod q)).Surjective) :
    RNS.is_admissible (offsetSet m) := by
  intro q hq
  have : NeZero q := ⟨hq.ne_zero⟩
  -- Count with residues instead of remainders.
  rw [← numResidues_eq_w m hq.pos, numResidues_eq_card_image]
  -- A residue `y` that no offset hits,
  obtain ⟨y, hy⟩ : ∃ y : ZMod q, ∀ i, (m i : ZMod q) ≠ y := by
    have h := hadm q hq
    unfold Function.Surjective at h
    push Not at h
    exact h
  -- is missing from the set of residues hit,
  have hnot : y ∉ Finset.univ.image (fun i => (m i : ZMod q)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact hy
  -- so that set has fewer than `q` members (`ZMod q` has exactly `q`).
  have hlt := Finset.card_lt_univ_of_notMem hnot
  rwa [ZMod.card] at hlt

end HardyLittlewood
