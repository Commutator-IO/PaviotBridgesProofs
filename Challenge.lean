/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib

/-!
# The trusted statements

Each statement here is written with Mathlib alone and left unproved; `Solution` proves exactly
the same statement through the library, and `lake comparator` (`comparator.json`) checks that it
does, with only `propext`, `Quot.sound` and `Classical.choice`.
-/

@[expose] public section

universe u v

open CategoryTheory

namespace Challenge.Paviot2026

/-- Proposition 5.1 of arXiv:2612.25357v1 in `Set`, its restoring-axiom half: inlined material
designations and densities come from a normalised material table (injective designations, every
material used) if and only if they satisfy the functional dependency. -/
theorem exists_normalization_iff {P S R : Type} (matDesig : P → S) (matDensity : P → R) :
    (∃ (Mt : Type) (partMat : P → Mt) (desig : Mt → S) (dens : Mt → R),
        Function.Injective desig ∧ Function.Surjective partMat ∧
        (∀ p, desig (partMat p) = matDesig p) ∧ ∀ p, dens (partMat p) = matDensity p) ↔
      ∀ p q, matDesig p = matDesig q → matDensity p = matDensity q := by
  sorry

/-- Appendix A, step 3(b): with injective designations and every material used, the materials
are in bijection with the designations that occur, through `designation`. -/
theorem exists_equiv_range {P Mt S : Type} (partMat : P → Mt) (desig : Mt → S)
    (hinj : Function.Injective desig) (hsurj : Function.Surjective partMat) :
    ∃ e : Mt ≃ Set.range (fun p ↦ desig (partMat p)), ∀ m, (e m : S) = desig m := by
  sorry

/-- Appendix A, step 2, in any category: if `f` factors as an effective epimorphism `e` followed
by a monomorphism, a morphism `g` factors through `e` exactly when `g` is constant on the
generalised elements that `f` identifies (the FD, with `f` the designation and `g` the density). -/
theorem factor_iff_of_effectiveEpi_mono {C : Type u} [CategoryTheory.Category.{v} C] {P S R I : C}
    (f : P ⟶ S) (g : P ⟶ R) (e : P ⟶ I) (m : I ⟶ S) [CategoryTheory.EffectiveEpi e]
    [CategoryTheory.Mono m] (hfac : e ≫ m = f) :
    (∀ ⦃Z : C⦄ (x y : Z ⟶ P), x ≫ f = y ≫ f → x ≫ g = y ≫ g) ↔ ∃ d : I ⟶ R, e ≫ d = g := by
  sorry

end Challenge.Paviot2026
