/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib

/-!
# The Part–Material bridge (Paviot–Fortineau–Lamouri 2026, Section 5)

T. Paviot, V. Fortineau, S. Lamouri, *Toposes as Bridges for Verifying Semantic Interoperability
Across Lifecycle Bill-of-Materials Views*, arXiv:2612.25357v1 (2026), Section 5 and Appendix A.

The paper compares two theories of a part and its material.

* `𝕋_A` (denormalised): sorts `Part`, `String`, `Real`; six attributes of a part, among them the
  material's designation and density; one axiom, the functional dependency (FD)
  `mat_desig(p₁) = mat_desig(p₂) ⊢ mat_density(p₁) = mat_density(p₂)`.
* `𝕋_B` (normalised): sorts `Part`, `Material`, `String`, `Real`; the material is an entity
  referenced by `part_mat`, with its own `designation` and `density`; two axioms, `designation`
  injective and `part_mat` surjective.

Proposition 5.1 states that the categories of models are equivalent, in every Grothendieck topos,
and that the equivalence "depends essentially" on the three axioms. This file proves the
statement for models in `Set` (here `Type`), with homomorphisms of many-sorted structures:

* `flatten : ModelB ⥤ ModelA` (the paper's `F`) is an equivalence of categories
  (`flatten_isEquivalence`), with `granularize` (the paper's `G`, on objects) as a
  quasi-inverse on objects (`flattenGranularizeIso`, `granularizeFlattenIso`);
* the FD is necessary and sufficient for a structure of the signature of `𝕋_A` to be isomorphic
  to a flattened model (`exists_iso_flatten_iff`), so it is the restoring axiom of Section 5.2.4;
* without injectivity the flattening fails the FD (`not_fd_flatten_of_not_injective`), and without
  surjectivity two structures with different numbers of materials have the same flattening
  (`flatten_eq_of_not_surjective`).

Models in other categories are in `PaviotBridges.Paviot2026.Categorical`; classifying toposes
and the definitional-extension argument of Appendix A are not formalised.
-/

@[expose] public section

namespace PaviotBridges.Paviot2026

/-! ## The signature of `𝕋_A` and its models -/

/-- A structure for the signature of `𝕋_A`, with no axiom: a model of `𝕋_{A'}` in the paper. -/
structure PreModelA where
  /-- The sort of parts. -/
  Part : Type
  /-- The sort of strings. -/
  Str : Type
  /-- The sort of reals. -/
  Re : Type
  /-- Part identifier. -/
  pid : Part → Str
  /-- Part name. -/
  pname : Part → Str
  /-- Material designation, inlined in the part. -/
  matDesig : Part → Str
  /-- Manufacturer. -/
  manuf : Part → Str
  /-- Material density, inlined in the part. -/
  matDensity : Part → Re
  /-- Mass. -/
  mass : Part → Re

namespace PreModelA

/-- The functional dependency of `𝕋_A`: parts with the same material designation have the same
density. -/
def FD (N : PreModelA) : Prop :=
  ∀ p q, N.matDesig p = N.matDesig q → N.matDensity p = N.matDensity q

/-- A homomorphism of structures of the signature of `𝕋_A`. -/
@[ext]
structure Hom (N N' : PreModelA) where
  /-- The map on parts. -/
  part : N.Part → N'.Part
  /-- The map on strings. -/
  str : N.Str → N'.Str
  /-- The map on reals. -/
  re : N.Re → N'.Re
  pid : ∀ p, N'.pid (part p) = str (N.pid p)
  pname : ∀ p, N'.pname (part p) = str (N.pname p)
  matDesig : ∀ p, N'.matDesig (part p) = str (N.matDesig p)
  manuf : ∀ p, N'.manuf (part p) = str (N.manuf p)
  matDensity : ∀ p, N'.matDensity (part p) = re (N.matDensity p)
  mass : ∀ p, N'.mass (part p) = re (N.mass p)

/-- The identity homomorphism. -/
def Hom.id (N : PreModelA) : Hom N N where
  part := fun p ↦ p
  str := fun s ↦ s
  re := fun r ↦ r
  pid := fun _ ↦ rfl
  pname := fun _ ↦ rfl
  matDesig := fun _ ↦ rfl
  manuf := fun _ ↦ rfl
  matDensity := fun _ ↦ rfl
  mass := fun _ ↦ rfl

/-- Composition of homomorphisms. -/
def Hom.comp {N N' N'' : PreModelA} (f : Hom N N') (g : Hom N' N'') : Hom N N'' where
  part := fun p ↦ g.part (f.part p)
  str := fun s ↦ g.str (f.str s)
  re := fun r ↦ g.re (f.re r)
  pid := fun p ↦ by rw [g.pid, f.pid]
  pname := fun p ↦ by rw [g.pname, f.pname]
  matDesig := fun p ↦ by rw [g.matDesig, f.matDesig]
  manuf := fun p ↦ by rw [g.manuf, f.manuf]
  matDensity := fun p ↦ by rw [g.matDensity, f.matDensity]
  mass := fun p ↦ by rw [g.mass, f.mass]

open CategoryTheory in
instance : Category PreModelA where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp

end PreModelA

/-- A model of `𝕋_A` in `Type`: a structure satisfying the functional dependency. -/
structure ModelA extends PreModelA where
  fd : toPreModelA.FD

open CategoryTheory

instance : Category ModelA where
  Hom N N' := PreModelA.Hom N.toPreModelA N'.toPreModelA
  id N := PreModelA.Hom.id N.toPreModelA
  comp f g := PreModelA.Hom.comp f g

/-! ## The signature of `𝕋_B` and its models -/

/-- A structure for the signature of `𝕋_B`, with no axiom. -/
structure PreModelB where
  /-- The sort of parts. -/
  Part : Type
  /-- The sort of materials. -/
  Mat : Type
  /-- The sort of strings. -/
  Str : Type
  /-- The sort of reals. -/
  Re : Type
  /-- Part identifier. -/
  pid : Part → Str
  /-- Part name. -/
  pname : Part → Str
  /-- Manufacturer. -/
  manuf : Part → Str
  /-- The material a part is made of (`part_mat`). -/
  partMat : Part → Mat
  /-- Mass. -/
  mass : Part → Re
  /-- Material designation. -/
  desig : Mat → Str
  /-- Material density. -/
  dens : Mat → Re

namespace PreModelB

/-- A homomorphism of structures of the signature of `𝕋_B`. -/
@[ext]
structure Hom (M M' : PreModelB) where
  /-- The map on parts. -/
  part : M.Part → M'.Part
  /-- The map on materials. -/
  mat : M.Mat → M'.Mat
  /-- The map on strings. -/
  str : M.Str → M'.Str
  /-- The map on reals. -/
  re : M.Re → M'.Re
  pid : ∀ p, M'.pid (part p) = str (M.pid p)
  pname : ∀ p, M'.pname (part p) = str (M.pname p)
  manuf : ∀ p, M'.manuf (part p) = str (M.manuf p)
  partMat : ∀ p, M'.partMat (part p) = mat (M.partMat p)
  mass : ∀ p, M'.mass (part p) = re (M.mass p)
  desig : ∀ m, M'.desig (mat m) = str (M.desig m)
  dens : ∀ m, M'.dens (mat m) = re (M.dens m)

/-- The flattening of a structure of the signature of `𝕋_B` (the paper's `F`, Appendix A, step 1):
the material's attributes become attributes of the part, composed through `part_mat`. -/
def flatten (M : PreModelB) : PreModelA where
  Part := M.Part
  Str := M.Str
  Re := M.Re
  pid := M.pid
  pname := M.pname
  matDesig := fun p ↦ M.desig (M.partMat p)
  manuf := M.manuf
  matDensity := fun p ↦ M.dens (M.partMat p)
  mass := M.mass

/-- In a flattening, the FD holds as soon as `designation` is injective (Appendix A, step 1). -/
theorem fd_flatten (M : PreModelB) (hinj : Function.Injective M.desig) : M.flatten.FD :=
  fun p q h ↦ by
    change M.dens (M.partMat p) = M.dens (M.partMat q)
    rw [hinj h]

end PreModelB

/-- A model of `𝕋_B` in `Type`: `designation` injective and `part_mat` surjective. -/
structure ModelB extends PreModelB where
  inj : Function.Injective toPreModelB.desig
  surj : Function.Surjective toPreModelB.partMat

namespace PreModelB

/-- The identity homomorphism. -/
def Hom.id (M : PreModelB) : Hom M M where
  part := fun p ↦ p
  mat := fun m ↦ m
  str := fun s ↦ s
  re := fun r ↦ r
  pid := fun _ ↦ rfl
  pname := fun _ ↦ rfl
  manuf := fun _ ↦ rfl
  partMat := fun _ ↦ rfl
  mass := fun _ ↦ rfl
  desig := fun _ ↦ rfl
  dens := fun _ ↦ rfl

/-- Composition of homomorphisms. -/
def Hom.comp {M M' M'' : PreModelB} (f : Hom M M') (g : Hom M' M'') : Hom M M'' where
  part := fun p ↦ g.part (f.part p)
  mat := fun m ↦ g.mat (f.mat m)
  str := fun s ↦ g.str (f.str s)
  re := fun r ↦ g.re (f.re r)
  pid := fun p ↦ by rw [g.pid, f.pid]
  pname := fun p ↦ by rw [g.pname, f.pname]
  manuf := fun p ↦ by rw [g.manuf, f.manuf]
  partMat := fun p ↦ by rw [g.partMat, f.partMat]
  mass := fun p ↦ by rw [g.mass, f.mass]
  desig := fun m ↦ by rw [g.desig, f.desig]
  dens := fun m ↦ by rw [g.dens, f.dens]

/-- The flattening of a homomorphism. -/
def Hom.flatten {M M' : PreModelB} (f : Hom M M') : PreModelA.Hom M.flatten M'.flatten where
  part := f.part
  str := f.str
  re := f.re
  pid := f.pid
  pname := f.pname
  matDesig := fun p ↦ (congrArg M'.desig (f.partMat p)).trans (f.desig (M.partMat p))
  manuf := f.manuf
  matDensity := fun p ↦ (congrArg M'.dens (f.partMat p)).trans (f.dens (M.partMat p))
  mass := f.mass

end PreModelB

instance : Category ModelB where
  Hom M M' := PreModelB.Hom M.toPreModelB M'.toPreModelB
  id M := PreModelB.Hom.id M.toPreModelB
  comp f g := PreModelB.Hom.comp f g

/-! ## Flattening and granularization -/

/-- The flattening of a model of `𝕋_B`, a model of `𝕋_A`. -/
def ModelB.flattenObj (M : ModelB) : ModelA where
  toPreModelA := M.toPreModelB.flatten
  fd := M.toPreModelB.fd_flatten M.inj

/-- The flattening functor `F : 𝕋_B-Mod(Set) ⥤ 𝕋_A-Mod(Set)`. -/
def flatten : ModelB ⥤ ModelA where
  obj := ModelB.flattenObj
  map f := PreModelB.Hom.flatten f
  map_id _ := rfl
  map_comp _ _ := rfl

namespace ModelA

variable (N : ModelA)

/-- The material sort of the granularization: the image of `mat_desig` (Appendix A, step 2). -/
abbrev GMat : Type := Set.range N.matDesig

/-- The density of a material of the granularization: that of any part with this designation,
well defined by the FD. -/
noncomputable def gDens (m : N.GMat) : N.Re :=
  N.matDensity m.2.choose

theorem gDens_eq (p : N.Part) (m : N.GMat) (hm : N.matDesig p = m.1) :
    N.gDens m = N.matDensity p :=
  N.fd _ _ (m.2.choose_spec.trans hm.symm)

/-- The granularization of a model of `𝕋_A` (the paper's `G` on objects): materials are the
designations that occur. -/
noncomputable def granularize : ModelB where
  Part := N.Part
  Mat := N.GMat
  Str := N.Str
  Re := N.Re
  pid := N.pid
  pname := N.pname
  manuf := N.manuf
  partMat := fun p ↦ ⟨N.matDesig p, p, rfl⟩
  mass := N.mass
  desig := Subtype.val
  dens := N.gDens
  inj := Subtype.val_injective
  surj := fun ⟨_, p, hp⟩ ↦ ⟨p, Subtype.ext hp⟩

end ModelA

/-- `F ∘ G ≅ Id` on objects (Appendix A, step 3(a)). -/
noncomputable def flattenGranularizeIso (N : ModelA) : flatten.obj N.granularize ≅ N where
  hom :=
    { part := fun p ↦ p
      str := fun s ↦ s
      re := fun r ↦ r
      pid := fun _ ↦ rfl
      pname := fun _ ↦ rfl
      matDesig := fun _ ↦ rfl
      manuf := fun _ ↦ rfl
      matDensity := fun p ↦ (N.gDens_eq p _ rfl).symm
      mass := fun _ ↦ rfl }
  inv :=
    { part := fun p ↦ p
      str := fun s ↦ s
      re := fun r ↦ r
      pid := fun _ ↦ rfl
      pname := fun _ ↦ rfl
      matDesig := fun _ ↦ rfl
      manuf := fun _ ↦ rfl
      matDensity := fun p ↦ N.gDens_eq p _ rfl
      mass := fun _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

namespace ModelB

variable (M : ModelB)

/-- The material of the granularized flattening attached to a material of `M`. -/
def toGMat (m : M.Mat) : (flatten.obj M).GMat :=
  ⟨M.desig m, (M.surj m).elim fun p hp ↦ ⟨p, by
    change M.desig (M.partMat p) = M.desig m
    rw [hp]⟩⟩

/-- The material of `M` attached to a material of the granularized flattening. -/
noncomputable def ofGMat (x : (flatten.obj M).GMat) : M.Mat :=
  M.partMat x.2.choose

theorem desig_ofGMat (x : (flatten.obj M).GMat) : M.desig (M.ofGMat x) = x.1 :=
  x.2.choose_spec

theorem ofGMat_toGMat (m : M.Mat) : M.ofGMat (M.toGMat m) = m :=
  M.inj (M.desig_ofGMat _)

theorem toGMat_ofGMat (x : (flatten.obj M).GMat) : M.toGMat (M.ofGMat x) = x :=
  Subtype.ext (M.desig_ofGMat x)

theorem gDens_toGMat (m : M.Mat) : (flatten.obj M).gDens (M.toGMat m) = M.dens m := by
  obtain ⟨p, rfl⟩ := M.surj m
  exact (flatten.obj M).gDens_eq p _ rfl

end ModelB

/-- `G ∘ F ≅ Id` on objects (Appendix A, step 3(b)): `designation` is a bijection from the
materials of `M` onto the designations that occur. -/
noncomputable def granularizeFlattenIso (M : ModelB) : (flatten.obj M).granularize ≅ M where
  hom :=
    { part := fun p ↦ p
      mat := M.ofGMat
      str := fun s ↦ s
      re := fun r ↦ r
      pid := fun _ ↦ rfl
      pname := fun _ ↦ rfl
      manuf := fun _ ↦ rfl
      partMat := fun p ↦ by
        change M.partMat p = M.ofGMat (M.toGMat (M.partMat p))
        rw [M.ofGMat_toGMat]
      mass := fun _ ↦ rfl
      desig := M.desig_ofGMat
      dens := fun x ↦ by
        change M.dens (M.ofGMat x) = (flatten.obj M).gDens x
        conv_rhs => rw [← M.toGMat_ofGMat x]
        rw [M.gDens_toGMat] }
  inv :=
    { part := fun p ↦ p
      mat := M.toGMat
      str := fun s ↦ s
      re := fun r ↦ r
      pid := fun _ ↦ rfl
      pname := fun _ ↦ rfl
      manuf := fun _ ↦ rfl
      partMat := fun _ ↦ rfl
      mass := fun _ ↦ rfl
      desig := fun _ ↦ rfl
      dens := M.gDens_toGMat }
  hom_inv_id := PreModelB.Hom.ext rfl (funext M.toGMat_ofGMat) rfl rfl
  inv_hom_id := PreModelB.Hom.ext rfl (funext M.ofGMat_toGMat) rfl rfl

/-! ## Proposition 5.1 in `Set` -/

instance : flatten.Faithful where
  map_injective {M M'} f g h := by
    have hp : f.part = g.part := congrArg PreModelA.Hom.part h
    have hs : f.str = g.str := congrArg PreModelA.Hom.str h
    have hr : f.re = g.re := congrArg PreModelA.Hom.re h
    refine PreModelB.Hom.ext hp (funext fun m ↦ ?_) hs hr
    obtain ⟨p, rfl⟩ := M.surj m
    rw [← f.partMat, ← g.partMat, hp]

/-- The material component of the preimage of a homomorphism of flattenings. -/
noncomputable def preimageMat {M M' : ModelB} (g : flatten.obj M ⟶ flatten.obj M') (m : M.Mat) :
    M'.Mat :=
  M'.partMat (g.part (M.surj m).choose)

theorem preimageMat_partMat {M M' : ModelB} (g : flatten.obj M ⟶ flatten.obj M') (p : M.Part) :
    preimageMat g (M.partMat p) = M'.partMat (g.part p) := by
  apply M'.inj
  have key : ∀ q : M.Part, M'.desig (M'.partMat (g.part q)) = g.str (M.desig (M.partMat q)) :=
    g.matDesig
  exact (key _).trans ((congrArg (fun m ↦ g.str (M.desig m))
    (M.surj (M.partMat p)).choose_spec).trans (key p).symm)

instance : flatten.Full where
  map_surjective {M M'} g := by
    refine ⟨
      { part := g.part
        mat := preimageMat g
        str := g.str
        re := g.re
        pid := g.pid
        pname := g.pname
        manuf := g.manuf
        partMat := fun p ↦ (preimageMat_partMat g p).symm
        mass := g.mass
        desig := fun m ↦ by
          obtain ⟨p, rfl⟩ := M.surj m
          rw [preimageMat_partMat]
          exact g.matDesig p
        dens := fun m ↦ by
          obtain ⟨p, rfl⟩ := M.surj m
          rw [preimageMat_partMat]
          exact g.matDensity p }, rfl⟩

instance : flatten.EssSurj where
  mem_essImage N := ⟨N.granularize, ⟨flattenGranularizeIso N⟩⟩

/-- **Proposition 5.1, in `Set`.** Flattening is an equivalence between the category of models of
`𝕋_B` and the category of models of `𝕋_A`. -/
instance flatten_isEquivalence : flatten.IsEquivalence where

/-- **Proposition 5.1, in `Set`**, as an equivalence of categories. -/
theorem nonempty_equivalence : Nonempty (ModelB ≌ ModelA) :=
  ⟨flatten.asEquivalence⟩

/-! ## The axioms are needed -/

namespace PreModelA

/-- The FD is invariant under isomorphism. -/
theorem FD.of_iso {N N' : PreModelA} (e : N ≅ N') (h : N'.FD) : N.FD := by
  intro p q hpq
  have hre : ∀ r, e.inv.re (e.hom.re r) = r := fun r ↦
    congrFun (congrArg Hom.re e.hom_inv_id) r
  have hd : N'.matDesig (e.hom.part p) = N'.matDesig (e.hom.part q) := by
    rw [e.hom.matDesig, e.hom.matDesig, hpq]
  have := h _ _ hd
  rw [e.hom.matDensity, e.hom.matDensity] at this
  rw [← hre (N.matDensity p), this, hre]

end PreModelA

/-- **Section 5.2.4, the restoring axiom.** A structure of the signature of `𝕋_A` is isomorphic
to the flattening of a model of `𝕋_B` if and only if it satisfies the FD. -/
theorem exists_iso_flatten_iff (N : PreModelA) :
    (∃ M : ModelB, Nonempty (M.toPreModelB.flatten ≅ N)) ↔ N.FD := by
  constructor
  · rintro ⟨M, ⟨e⟩⟩
    exact PreModelA.FD.of_iso e.symm (M.toPreModelB.fd_flatten M.inj)
  · intro h
    let N₀ : ModelA := ⟨N, h⟩
    let e := flattenGranularizeIso N₀
    exact ⟨N₀.granularize, ⟨⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩⟩

/-- The paper's example of an FD violation (Section 5.2.2, Test 4a): two parts with the same
designation and different densities. -/
def fdCounterexample : PreModelA where
  Part := Bool
  Str := Unit
  Re := Bool
  pid := fun _ ↦ ()
  pname := fun _ ↦ ()
  matDesig := fun _ ↦ ()
  manuf := fun _ ↦ ()
  matDensity := fun b ↦ b
  mass := fun b ↦ b

theorem not_fd_fdCounterexample : ¬ fdCounterexample.FD :=
  fun h ↦ Bool.false_ne_true (h false true rfl)

/-- **Test 4b.** Without the FD, a structure of the signature of `𝕋_A` need not come from any
model of `𝕋_B`. -/
theorem not_exists_iso_flatten_fdCounterexample :
    ¬ ∃ M : ModelB, Nonempty (M.toPreModelB.flatten ≅ fdCounterexample) :=
  fun h ↦ not_fd_fdCounterexample ((exists_iso_flatten_iff _).1 h)

/-- Two materials with the same designation and different densities, each used by a part. -/
def injCounterexample : PreModelB where
  Part := Bool
  Mat := Bool
  Str := Unit
  Re := Bool
  pid := fun _ ↦ ()
  pname := fun _ ↦ ()
  manuf := fun _ ↦ ()
  partMat := fun b ↦ b
  mass := fun b ↦ b
  desig := fun _ ↦ ()
  dens := fun b ↦ b

/-- Injectivity of `designation` is needed: without it, `part_mat` may be surjective and the
flattening violate the FD. -/
theorem not_fd_flatten_of_not_injective :
    Function.Surjective injCounterexample.partMat ∧ ¬ injCounterexample.flatten.FD :=
  ⟨fun b ↦ ⟨b, rfl⟩, fun h ↦ Bool.false_ne_true (h false true rfl)⟩

/-- One part, made of the first of two materials with distinct designations; the second
material is used by no part. -/
def surjCounterexample : PreModelB where
  Part := Unit
  Mat := Bool
  Str := Bool
  Re := Unit
  pid := fun _ ↦ false
  pname := fun _ ↦ false
  manuf := fun _ ↦ false
  partMat := fun _ ↦ false
  mass := fun _ ↦ ()
  desig := fun b ↦ b
  dens := fun _ ↦ ()

/-- The same part with only its material. -/
def surjCounterexample₀ : PreModelB where
  Part := Unit
  Mat := Unit
  Str := Bool
  Re := Unit
  pid := fun _ ↦ false
  pname := fun _ ↦ false
  manuf := fun _ ↦ false
  partMat := fun _ ↦ ()
  mass := fun _ ↦ ()
  desig := fun _ ↦ false
  dens := fun _ ↦ ()

/-- Surjectivity of `part_mat` is needed: two structures with injective designations, one of
them a model of `𝕋_B`, have the same flattening but different numbers of materials, so no
homomorphism between them is bijective on materials and the granularization of the flattening
does not recover the first. -/
theorem flatten_eq_of_not_surjective :
    Function.Injective surjCounterexample.desig ∧ ¬ Function.Surjective surjCounterexample.partMat ∧
      Function.Injective surjCounterexample₀.desig ∧
      Function.Surjective surjCounterexample₀.partMat ∧
      surjCounterexample.flatten = surjCounterexample₀.flatten ∧
      IsEmpty (surjCounterexample.Mat ≃ surjCounterexample₀.Mat) :=
  ⟨fun _ _ h ↦ h, fun h ↦ by
    obtain ⟨_, hp⟩ := h true
    exact Bool.false_ne_true hp,
    fun _ _ _ ↦ rfl, fun _ ↦ ⟨(), rfl⟩, rfl,
    ⟨fun e ↦ Bool.false_ne_true (e.injective (@Subsingleton.elim Unit _ _ _))⟩⟩

/-! ## Proposition 5.1 for one part sort, without structures -/

/-- **Proposition 5.1, the restoring axiom, unbundled.** Inlined designations and densities of
parts come from a normalised material table, with injective designations and every material used,
if and only if they satisfy the functional dependency. -/
theorem exists_normalization_iff {P S R : Type} (matDesig : P → S) (matDensity : P → R) :
    (∃ (Mt : Type) (partMat : P → Mt) (desig : Mt → S) (dens : Mt → R),
        Function.Injective desig ∧ Function.Surjective partMat ∧
        (∀ p, desig (partMat p) = matDesig p) ∧ ∀ p, dens (partMat p) = matDensity p) ↔
      ∀ p q, matDesig p = matDesig q → matDensity p = matDensity q := by
  constructor
  · rintro ⟨Mt, partMat, desig, dens, hinj, -, hd, hr⟩ p q h
    rw [← hr, ← hr, hinj ((hd p).trans (h.trans (hd q).symm))]
  · intro h
    refine ⟨Set.range matDesig, fun p ↦ ⟨matDesig p, p, rfl⟩, Subtype.val,
      fun m ↦ matDensity m.2.choose, Subtype.val_injective,
      fun ⟨_, p, hp⟩ ↦ ⟨p, Subtype.ext hp⟩, fun _ ↦ rfl, fun p ↦ ?_⟩
    exact h _ _ (Exists.choose_spec (p := fun q ↦ matDesig q = matDesig p) ⟨p, rfl⟩)

/-- **Appendix A, step 3(b), unbundled.** With injective designations and every material used,
the materials are in bijection with the designations that occur. -/
theorem exists_equiv_range {P Mt S : Type} (partMat : P → Mt) (desig : Mt → S)
    (hinj : Function.Injective desig) (hsurj : Function.Surjective partMat) :
    ∃ e : Mt ≃ Set.range (fun p ↦ desig (partMat p)), ∀ m, (e m : S) = desig m := by
  let f : Mt → Set.range (fun p ↦ desig (partMat p)) := fun m ↦
    ⟨desig m, by
      obtain ⟨p, rfl⟩ := hsurj m
      exact ⟨p, rfl⟩⟩
  refine ⟨Equiv.ofBijective f ⟨fun a b h ↦ hinj (congrArg Subtype.val h), ?_⟩, fun _ ↦ rfl⟩
  rintro ⟨_, p, rfl⟩
  exact ⟨partMat p, rfl⟩

end PaviotBridges.Paviot2026
