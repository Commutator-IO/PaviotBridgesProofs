/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import PaviotBridges.Paviot2026.PartMaterial

/-!
# A refinery stream: alkylation, element balances and isomers

Alkylation units of oil refineries combine isobutane with butenes into a branched octane used in
gasoline. With 1-butene and 2,2,4-trimethylpentane (isooctane) the overall reaction is

  `i-C₄H₁₀ + C₄H₈ → C₈H₁₈`,

and the feed also carries n-butane, an isomer of isobutane that does not take part.

A stream is described by a bill of materials whose lines name components. Two keys are in use:
the component itself and its molecular formula, which is what an element or mass balance needs.
This file states both bridges with `Paviot2026.exists_normalization_iff`:

* `alkylation_balanced`, `mass_balanced_of_balanced`, `alkylation_mass_balanced`: the reaction
  balances every element, and an element balance gives the mass balance for any atomic masses;
* `exists_formulaTable_molarMass`: the molar mass of each line comes from a table keyed
  injectively by formula, because the molar mass depends on the formula alone;
* `formula_not_injective`, `not_exists_formulaTable_tertiary`: isobutane and n-butane have the
  same formula, so a table keyed by formula cannot carry what tells them apart. Here that is the
  tertiary carbon of isobutane, the site of the reaction.

The formulas and the tertiary carbons are facts of structural chemistry; the atomic masses are
the conventional values of IUPAC, and no result depends on them.
-/

@[expose] public section

namespace PaviotBridges.Hua.Process

/-- The elements of the stream. -/
inductive Element
  | C
  | H
  deriving DecidableEq, Repr

/-- The components of the stream. -/
inductive Species
  | isobutane
  | nButane
  | butene
  | isooctane
  deriving DecidableEq, Repr

open Element Species

instance : Fintype Element := ⟨{C, H}, fun x ↦ by cases x <;> simp⟩

instance : Fintype Species :=
  ⟨{isobutane, nButane, butene, isooctane}, fun x ↦ by cases x <;> simp⟩

/-- The elements, listed. -/
theorem univ_element : (Finset.univ : Finset Element) = {C, H} := rfl

/-- The components, listed. -/
theorem univ_species : (Finset.univ : Finset Species) =
    {isobutane, nButane, butene, isooctane} := rfl

/-- Molecular formulas: isobutane and n-butane are C₄H₁₀, 1-butene C₄H₈, isooctane C₈H₁₈. -/
def formula : Species → Element → ℕ
  | isobutane, C => 4
  | isobutane, H => 10
  | nButane, C => 4
  | nButane, H => 10
  | butene, C => 4
  | butene, H => 8
  | isooctane, C => 8
  | isooctane, H => 18

/-- Stoichiometric coefficients of `i-C₄H₁₀ + C₄H₈ → C₈H₁₈`; n-butane does not react. -/
def nu : Species → ℤ
  | isobutane => -1
  | nButane => 0
  | butene => -1
  | isooctane => 1

/-- Whether the molecule has a carbon bonded to exactly three carbons. -/
def tertiary : Species → Bool
  | isobutane => true
  | nButane => false
  | butene => false
  | isooctane => true

/-- The reaction balances carbon and hydrogen. -/
theorem alkylation_balanced (e : Element) : ∑ s, nu s * (formula s e : ℤ) = 0 := by
  rw [univ_species]
  cases e <;> simp [nu, formula]

/-- An element balance gives a mass balance, whatever the atomic masses. -/
theorem mass_balanced_of_balanced {S E : Type} [Fintype S] [Fintype E] (n : S → E → ℕ)
    (ν : S → ℤ) (m : E → ℚ) (h : ∀ e, ∑ s, ν s * (n s e : ℤ) = 0) :
    ∑ s, (ν s : ℚ) * ∑ e, (n s e : ℚ) * m e = 0 := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [← Finset.sum_mul]
  have he := congrArg (fun z : ℤ ↦ (z : ℚ)) (h e)
  push_cast at he
  rw [he, zero_mul]

/-- Conventional atomic masses (IUPAC), in g/mol. -/
noncomputable def atomicMass : Element → ℚ
  | C => 12011 / 1000
  | H => 1008 / 1000

/-- The molar mass of a formula. -/
noncomputable def massOf (f : Element → ℕ) : ℚ := ∑ e, (f e : ℚ) * atomicMass e

/-- The molar mass of a component. -/
noncomputable def molarMass (s : Species) : ℚ := massOf (formula s)

/-- The alkylation conserves mass. -/
theorem alkylation_mass_balanced : ∑ s, (nu s : ℚ) * molarMass s = 0 :=
  mass_balanced_of_balanced formula nu atomicMass alkylation_balanced

/-- Isobutane and n-butane have the same formula. -/
theorem formula_isobutane_eq_nButane : formula isobutane = formula nButane := by
  funext e
  cases e <;> rfl

/-- The formula does not determine the component. -/
theorem formula_not_injective : ¬ Function.Injective formula :=
  fun h ↦ absurd (h formula_isobutane_eq_nButane) (by decide)

/-- The molar masses of the lines of a stream come from a table keyed injectively by formula. -/
theorem exists_formulaTable_molarMass {L : Type} (comp : L → Species) :
    ∃ (T : Type) (row : L → T) (key : T → Element → ℕ) (attr : T → ℚ),
      Function.Injective key ∧ Function.Surjective row ∧
      (∀ l, key (row l) = formula (comp l)) ∧ ∀ l, attr (row l) = molarMass (comp l) :=
  (Paviot2026.exists_normalization_iff (fun l ↦ formula (comp l))
    (fun l ↦ molarMass (comp l))).2 fun _ _ h ↦ congrArg massOf h

/-- **The obstruction.** A stream with an isobutane line and an n-butane line has no table keyed
injectively by formula that carries the tertiary carbon. -/
theorem not_exists_formulaTable_tertiary {L : Type} (comp : L → Species) (a b : L)
    (ha : comp a = isobutane) (hb : comp b = nButane) :
    ¬ ∃ (T : Type) (row : L → T) (key : T → Element → ℕ) (attr : T → Bool),
      Function.Injective key ∧ Function.Surjective row ∧
      (∀ l, key (row l) = formula (comp l)) ∧ ∀ l, attr (row l) = tertiary (comp l) := by
  intro hT
  have h := (Paviot2026.exists_normalization_iff (fun l ↦ formula (comp l))
    (fun l ↦ tertiary (comp l))).1 hT a b (by simp only [ha, hb, formula_isobutane_eq_nButane])
  simp [ha, hb, tertiary] at h

end PaviotBridges.Hua.Process
