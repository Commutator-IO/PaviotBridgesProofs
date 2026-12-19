/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import PaviotBridges

/-!
# The proofs of the trusted statements

The statements of `Challenge.lean`, word for word, proved through the library.
-/

@[expose] public section

namespace Challenge.Paviot2026

theorem exists_normalization_iff {P S R : Type} (matDesig : P → S) (matDensity : P → R) :
    (∃ (Mt : Type) (partMat : P → Mt) (desig : Mt → S) (dens : Mt → R),
        Function.Injective desig ∧ Function.Surjective partMat ∧
        (∀ p, desig (partMat p) = matDesig p) ∧ ∀ p, dens (partMat p) = matDensity p) ↔
      ∀ p q, matDesig p = matDesig q → matDensity p = matDensity q :=
  PaviotBridges.Paviot2026.exists_normalization_iff matDesig matDensity

theorem exists_equiv_range {P Mt S : Type} (partMat : P → Mt) (desig : Mt → S)
    (hinj : Function.Injective desig) (hsurj : Function.Surjective partMat) :
    ∃ e : Mt ≃ Set.range (fun p ↦ desig (partMat p)), ∀ m, (e m : S) = desig m :=
  PaviotBridges.Paviot2026.exists_equiv_range partMat desig hinj hsurj

end Challenge.Paviot2026
