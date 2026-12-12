/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import DeepMindBridge.Statement
import DeepMindBridge.Residues
import DeepMindBridge.ConstantPos
import DeepMindBridge.InfinitelyMany
import DeepMindBridge.LogIntegral
import DeepMindBridge.ConstantEq
import DeepMindBridge.Counting
import DeepMindBridge.Equivalence

/-!
# Bridge to Formal Conjectures (Google DeepMind)

Results proved about the exact statement of the first Hardy–Littlewood conjecture in
<https://github.com/google-deepmind/formal-conjectures>. See `DeepMindBridge/Statement.lean`.
-/

#print axioms HardyLittlewood.constant_pos
#print axioms HardyLittlewood.infinite_of_firstHardyLittlewoodConjectureFor
#print axioms HardyLittlewood.infinite_primeConstellations_of_firstHardyLittlewoodConjectureFor
#print axioms HardyLittlewood.constant_eq
#print axioms HardyLittlewood.primeTupleCounting_eq
#print axioms HardyLittlewood.logInt_isEquivalent
#print axioms HardyLittlewood.firstHardyLittlewoodConjectureFor_iff
