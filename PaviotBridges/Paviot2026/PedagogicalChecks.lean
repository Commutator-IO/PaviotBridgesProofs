/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import PaviotBridges.Paviot2026.PartMaterial

/-!
# The pedagogical solver checks (Paviot–Fortineau–Lamouri 2026, Table 14)

Table 14 of arXiv:2612.25357v1 lists eight Z3 checks on the Part–Material example: `sat` means
that a model exists, `unsat` that the negation of a property has no model. Each check is restated
here as a theorem about all structures in `Type`: a `sat` check becomes an explicit model, an
`unsat` check a universally quantified statement. The Z3 encodings themselves are not public;
the statements follow the interpretations printed in Table 14 and Section 5.

| Test | Z3 | Lean |
|---|---|---|
| 1 | sat | `test1_consistent` |
| 2 | unsat | `test2_fd_structural` |
| 3 | unsat | `test3_roundTrip_A`, `test3_roundTrip_B` |
| 4a | sat | `test4a_fd_violation` |
| 4b | unsat | `test4b_no_bridge` |
| 5 | sat | `test5_two_materials` |
| 6 | sat | `test6_restricted_bridge` |
| 7 | unsat | `test7_density_coherence` |
-/

@[expose] public section

namespace PaviotBridges.Paviot2026

open CategoryTheory

/-- A model of `𝕋_B` with two parts made of two materials (Table 6's Bearing Housing in AISI 304
and Wheel Flange in Ti-6Al-4V, with designations and densities as natural-number codes). -/
def twoMaterials : ModelB where
  Part := Bool
  Mat := Bool
  Str := ℕ
  Re := ℕ
  pid := fun b ↦ if b then 1 else 0
  pname := fun b ↦ if b then 1 else 0
  manuf := fun _ ↦ 0
  partMat := fun b ↦ b
  mass := fun b ↦ if b then 182 else 245
  desig := fun b ↦ if b then 6 else 304
  dens := fun b ↦ if b then 443 else 793
  inj := by
    intro a b h
    cases a <;> cases b <;> simp_all
  surj := fun b ↦ ⟨b, rfl⟩

/-- **Test 1 (sat).** The axioms of `𝕋_A` and `𝕋_B` have models, with parts. -/
theorem test1_consistent : ∃ (M : ModelB) (N : ModelA), Nonempty M.Part ∧ Nonempty N.Part :=
  ⟨twoMaterials, flatten.obj twoMaterials, ⟨true⟩, ⟨true⟩⟩

/-- **Test 2 (unsat).** In a model of `𝕋_B`, the FD holds through the normalisation: parts whose
materials have the same designation have the same density. -/
theorem test2_fd_structural (M : ModelB) (p q : M.Part)
    (h : M.desig (M.partMat p) = M.desig (M.partMat q)) :
    M.dens (M.partMat p) = M.dens (M.partMat q) :=
  M.toPreModelB.fd_flatten M.inj p q h

/-- **Test 3 (unsat), from `𝕋_A`.** Flattening the granularization gives back an isomorphic
model. -/
theorem test3_roundTrip_A (N : ModelA) : Nonempty (flatten.obj N.granularize ≅ N) :=
  ⟨flattenGranularizeIso N⟩

/-- **Test 3 (unsat), from `𝕋_B`.** Granularizing the flattening gives back an isomorphic model. -/
theorem test3_roundTrip_B (M : ModelB) : Nonempty ((flatten.obj M).granularize ≅ M) :=
  ⟨granularizeFlattenIso M⟩

/-- **Test 4a (sat).** Without the FD (`𝕋_{A'}`), a structure may violate it. -/
theorem test4a_fd_violation : ∃ N : PreModelA, ¬ N.FD :=
  ⟨fdCounterexample, not_fd_fdCounterexample⟩

/-- **Test 4b (unsat).** A structure violating the FD is isomorphic to no flattened model of
`𝕋_B`. -/
theorem test4b_no_bridge (N : PreModelA) (h : ¬ N.FD) (M : ModelB) :
    IsEmpty (M.toPreModelB.flatten ≅ N) :=
  ⟨fun e ↦ h ((exists_iso_flatten_iff N).1 ⟨M, ⟨e⟩⟩)⟩

/-- **Test 5 (sat).** A model of `𝕋_B` may have several materials. -/
theorem test5_two_materials : ∃ (M : ModelB) (m₁ m₂ : M.Mat), m₁ ≠ m₂ :=
  ⟨twoMaterials, false, true, Bool.false_ne_true⟩

/-- **Test 6 (sat), for every structure.** The restricted bridge without density: every structure
of the signature of `𝕋_A`, with or without the FD, matches a model of `𝕋_B` on the five other
attributes. -/
theorem test6_restricted_bridge (N : PreModelA) :
    ∃ (M : ModelB) (hP : M.Part = N.Part) (hS : M.Str = N.Str) (hR : M.Re = N.Re),
      (∀ p, cast hS (M.pid (cast hP.symm p)) = N.pid p) ∧
      (∀ p, cast hS (M.pname (cast hP.symm p)) = N.pname p) ∧
      (∀ p, cast hS (M.desig (M.partMat (cast hP.symm p))) = N.matDesig p) ∧
      (∀ p, cast hR (M.mass (cast hP.symm p)) = N.mass p) ∧
      (∀ p, cast hS (M.manuf (cast hP.symm p)) = N.manuf p) :=
  ⟨{ Part := N.Part
     Mat := Set.range N.matDesig
     Str := N.Str
     Re := N.Re
     pid := N.pid
     pname := N.pname
     manuf := N.manuf
     partMat := fun p ↦ ⟨N.matDesig p, p, rfl⟩
     mass := N.mass
     desig := Subtype.val
     dens := fun m ↦ N.matDensity m.2.choose
     inj := Subtype.val_injective
     surj := fun ⟨_, p, hp⟩ ↦ ⟨p, Subtype.ext hp⟩ },
    rfl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **Test 7 (unsat).** The FD forces density coherence in `𝕋_B` without injectivity: in a
structure of the signature of `𝕋_B` whose `part_mat` is surjective and whose flattening satisfies
the FD, materials with the same designation have the same density. -/
theorem test7_density_coherence (M : PreModelB) (hsurj : Function.Surjective M.partMat)
    (hfd : M.flatten.FD) (m₁ m₂ : M.Mat) (h : M.desig m₁ = M.desig m₂) : M.dens m₁ = M.dens m₂ := by
  obtain ⟨p, rfl⟩ := hsurj m₁
  obtain ⟨q, rfl⟩ := hsurj m₂
  exact hfd p q h

end PaviotBridges.Paviot2026
