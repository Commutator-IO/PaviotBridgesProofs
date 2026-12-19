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

* `flatten : ModelB ⥤ ModelA` (the paper's `F`, Appendix A, step 1) and
  `granularize : ModelA ⥤ ModelB` (the paper's `G`, step 2) form an adjoint equivalence
  `flattenEquivalence`, whose unit and counit are built from `granularizeFlattenIso` and
  `flattenGranularizeIso` (step 3); `flattenGranularizeAdjunction` is `F ⊣ G`, and `flatten` is
  also shown full, faithful and essentially surjective (`flatten_isEquivalence`);
* the FD is necessary and sufficient for a structure of the signature of `𝕋_A` to be isomorphic
  to a flattened model (`exists_iso_flatten_iff`), so it is the restoring axiom of Section 5.2.4;
* without injectivity the flattening fails the FD (`not_fd_flatten_of_not_injective`), and without
  surjectivity two structures with different numbers of materials have the same flattening
  (`flatten_eq_of_not_surjective`).

## Appendix A, the common definitional extension

The appendix's topos-theoretic justification extends `𝕋_A` by a sort `Material`, the image of
`mat_desig`, with `designation` the inclusion, `part_mat` the corestriction and `density` defined
through the FD; it extends `𝕋_B` by `mat_desig` and `mat_density`, the composites of step 1; it
says that each extension satisfies the axioms of the other, so that the two coincide, and
concludes with Caramello (*Theories, Sites, Toposes*, Chapter 2) that definitional extensions
preserve classifying toposes. In `Set` this file proves:

* the two extensions have the same models, as structures of the common signature
  (`PreModelC.extA_iff_extB`): the FD follows from the defining equations and injectivity;
* the `𝕋_B` side is definitional: the reduct `ModelC.forgetB` is an equivalence (`ModelC.equivB`)
  and even a bijection on models (`ModelC.toModelB_toModelC`, `ModelB.toModelC_toModelB`);
* the `𝕋_A` side is definitional: the reduct `ModelC.forgetA` is an equivalence
  (`ModelC.forgetA_isEquivalence`, `ModelC.equivA`), with the image construction `ModelA.extend`
  as a section (`ModelA.toModelC_toModelA`, `ModelA.extendForgetAIso`); here the sort `Material`
  is determined up to a unique isomorphism, not on the nose;
* the reduct to `𝕋_A` is the flattening of the reduct to `𝕋_B` (`ModelC.forgetAIso`), and the
  extension on the `𝕋_A` side followed by the reduct to `𝕋_B` is the granularization
  (`ModelA.extend_comp_forgetB`), so `F` and `G` factor through the common extension.

Not proved here: the extensions are stated as structures in `Type`, not as geometric theories
with formulas defining the new symbols, and the preservation of classifying toposes by
definitional extensions is not formalised; models in other categories are in
`PaviotBridges.Paviot2026.Categorical`, classifying toposes in
`PaviotBridges.Paviot2026.Classifying`.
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

/-! ## Granularization as a functor, and the adjoint equivalence -/

namespace ModelA

/-- The map on materials induced by a homomorphism of models of `𝕋_A`: a designation that occurs
goes to its image, which occurs again. -/
def GMat.map {N N' : ModelA} (f : N ⟶ N') (m : N.GMat) : N'.GMat :=
  ⟨f.str m.1, by
    obtain ⟨p, hp⟩ := m.2
    exact ⟨f.part p, (f.matDesig p).trans (congrArg f.str hp)⟩⟩

/-- Homomorphisms commute with the density of the granularization. -/
theorem gDens_map {N N' : ModelA} (f : N ⟶ N') (m : N.GMat) :
    N'.gDens (GMat.map f m) = f.re (N.gDens m) := by
  obtain ⟨p, hp⟩ := m.2
  rw [N.gDens_eq p m hp, N'.gDens_eq (f.part p) (GMat.map f m)
    ((f.matDesig p).trans (congrArg f.str hp)), f.matDensity]

end ModelA

/-- The granularization functor `G : 𝕋_A-Mod(Set) ⥤ 𝕋_B-Mod(Set)` (Appendix A, step 2): on
objects `ModelA.granularize`, on homomorphisms the same maps on parts, strings and reals, and on
materials the map induced on the designations that occur. -/
noncomputable def granularize : ModelA ⥤ ModelB where
  obj N := N.granularize
  map f :=
    { part := f.part
      mat := ModelA.GMat.map f
      str := f.str
      re := f.re
      pid := f.pid
      pname := f.pname
      manuf := f.manuf
      partMat := fun p ↦ Subtype.ext (f.matDesig p)
      mass := f.mass
      desig := fun _ ↦ rfl
      dens := ModelA.gDens_map f }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **Proposition 5.1, in `Set`, with both functors.** `F = flatten` and `G = granularize` form
an adjoint equivalence: the unit `Id ≅ G ∘ F` is `granularizeFlattenIso` (Appendix A, step 3(b))
and the counit `F ∘ G ≅ Id` is `flattenGranularizeIso` (step 3(a)), both natural, and they
satisfy the triangle identity. -/
noncomputable def flattenEquivalence : ModelB ≌ ModelA where
  functor := flatten
  inverse := granularize
  unitIso := NatIso.ofComponents (fun M ↦ (granularizeFlattenIso M).symm)
    fun g ↦ PreModelB.Hom.ext rfl (funext fun m ↦ Subtype.ext (g.desig m)) rfl rfl
  counitIso := NatIso.ofComponents flattenGranularizeIso fun _ ↦ rfl
  functor_unitIso_comp _ := rfl

/-- The adjunction `F ⊣ G` of the equivalence. -/
noncomputable def flattenGranularizeAdjunction : flatten ⊣ granularize :=
  flattenEquivalence.toAdjunction

instance granularize_isEquivalence : granularize.IsEquivalence :=
  flattenEquivalence.isEquivalence_inverse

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

/-! ## Appendix A: the common definitional extension -/

/-- A structure for the signature of the common extension of `𝕋_A` and `𝕋_B`: the signature of
`𝕋_B` together with the inlined attributes `mat_desig` and `mat_density` of `𝕋_A`. -/
structure PreModelC extends PreModelB where
  /-- Material designation, inlined in the part. -/
  matDesig : Part → Str
  /-- Material density, inlined in the part. -/
  matDensity : Part → Re

namespace PreModelC

/-- The reduct of a structure of the common signature to the signature of `𝕋_A`. -/
def toPreModelA (C : PreModelC) : PreModelA where
  Part := C.Part
  Str := C.Str
  Re := C.Re
  pid := C.pid
  pname := C.pname
  matDesig := C.matDesig
  manuf := C.manuf
  matDensity := C.matDensity
  mass := C.mass

/-- The axioms of `𝕋_A` extended by the sort `Material` (Appendix A, "on the `𝕋_A` side"):
the FD; `designation` injective, `part_mat` surjective and `designation ∘ part_mat = mat_desig`,
which make `Material` the image of `mat_desig`, `designation` its inclusion and `part_mat` the
corestriction; and `density ∘ part_mat = mat_density`, the density defined through the FD. -/
structure ExtA (C : PreModelC) : Prop where
  fd : C.toPreModelA.FD
  inj : Function.Injective C.desig
  surj : Function.Surjective C.partMat
  desig_partMat : ∀ p, C.desig (C.partMat p) = C.matDesig p
  dens_partMat : ∀ p, C.dens (C.partMat p) = C.matDensity p

/-- The axioms of `𝕋_B` extended by `mat_desig` and `mat_density`, defined as the composites of
step 1 (Appendix A, "on the `𝕋_B` side"). -/
structure ExtB (C : PreModelC) : Prop where
  inj : Function.Injective C.desig
  surj : Function.Surjective C.partMat
  desig_partMat : ∀ p, C.desig (C.partMat p) = C.matDesig p
  dens_partMat : ∀ p, C.dens (C.partMat p) = C.matDensity p

/-- **Appendix A, "the two extensions coincide".** The extension of `𝕋_A` and the extension of
`𝕋_B` have the same models: the FD follows from the defining equations and injectivity. -/
theorem extA_iff_extB (C : PreModelC) : C.ExtA ↔ C.ExtB := by
  refine ⟨fun h ↦ ⟨h.inj, h.surj, h.desig_partMat, h.dens_partMat⟩, fun h ↦ ⟨?_, h.inj, h.surj,
    h.desig_partMat, h.dens_partMat⟩⟩
  intro p q hpq
  change C.matDesig p = C.matDesig q at hpq
  change C.matDensity p = C.matDensity q
  rw [← h.dens_partMat, ← h.dens_partMat,
    h.inj ((h.desig_partMat p).trans (hpq.trans (h.desig_partMat q).symm))]

/-- A homomorphism of structures of the common signature. -/
structure Hom (C C' : PreModelC) extends PreModelB.Hom C.toPreModelB C'.toPreModelB where
  matDesig : ∀ p, C'.matDesig (part p) = str (C.matDesig p)
  matDensity : ∀ p, C'.matDensity (part p) = re (C.matDensity p)

/-- The identity homomorphism. -/
def Hom.id (C : PreModelC) : Hom C C where
  toHom := PreModelB.Hom.id C.toPreModelB
  matDesig := fun _ ↦ rfl
  matDensity := fun _ ↦ rfl

/-- Composition of homomorphisms. -/
def Hom.comp {C C' C'' : PreModelC} (f : Hom C C') (g : Hom C' C'') : Hom C C'' where
  toHom := f.toHom.comp g.toHom
  matDesig := fun p ↦ (g.matDesig (f.part p)).trans (congrArg g.str (f.matDesig p))
  matDensity := fun p ↦ (g.matDensity (f.part p)).trans (congrArg g.re (f.matDensity p))

end PreModelC

/-- A model in `Type` of the common definitional extension: a structure of the common signature
satisfying the axioms of `PreModelC.ExtB` (equivalently `PreModelC.ExtA`). -/
structure ModelC extends PreModelC where
  ax : toPreModelC.ExtB

instance : Category ModelC where
  Hom C C' := PreModelC.Hom C.toPreModelC C'.toPreModelC
  id C := PreModelC.Hom.id C.toPreModelC
  comp f g := PreModelC.Hom.comp f g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

namespace ModelC

/-- The reduct of a model of the extension to `𝕋_B`. -/
def toModelB (C : ModelC) : ModelB := ⟨C.toPreModelB, C.ax.inj, C.ax.surj⟩

/-- The reduct of a model of the extension to `𝕋_A`. -/
def toModelA (C : ModelC) : ModelA :=
  ⟨C.toPreModelA, ((PreModelC.extA_iff_extB _).2 C.ax).fd⟩

/-- Forgetting `mat_desig` and `mat_density`: from the extension to `𝕋_B`. -/
def forgetB : ModelC ⥤ ModelB where
  obj := toModelB
  map f := f.toHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forgetting `Material`, `part_mat`, `designation` and `density`: from the extension to
`𝕋_A`. -/
def forgetA : ModelC ⥤ ModelA where
  obj := toModelA
  map f :=
    { part := f.part
      str := f.str
      re := f.re
      pid := f.pid
      pname := f.pname
      matDesig := f.matDesig
      manuf := f.manuf
      matDensity := f.matDensity
      mass := f.mass }
  map_id _ := rfl
  map_comp _ _ := rfl

end ModelC

namespace ModelB

/-- A model of `𝕋_B` extended by `mat_desig` and `mat_density`, defined as the composites of
step 1. -/
def toModelC (M : ModelB) : ModelC where
  toPreModelB := M.toPreModelB
  matDesig p := M.desig (M.partMat p)
  matDensity p := M.dens (M.partMat p)
  ax := ⟨M.inj, M.surj, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The extension functor on the `𝕋_B` side. -/
def extend : ModelB ⥤ ModelC where
  obj := toModelC
  map f :=
    { toHom := f
      matDesig := (PreModelB.Hom.flatten f).matDesig
      matDensity := (PreModelB.Hom.flatten f).matDensity }
  map_id _ := rfl
  map_comp _ _ := rfl

theorem toModelC_toModelB (M : ModelB) : M.toModelC.toModelB = M := rfl

end ModelB

/-- **Appendix A, the `𝕋_B` side is definitional, strictly.** A model of the extension is the
extension of its reduct to `𝕋_B`: `mat_desig` and `mat_density` are determined by the rest. With
`ModelB.toModelC_toModelB`, models of the extension and models of `𝕋_B` are in bijection. -/
theorem ModelC.toModelB_toModelC (C : ModelC) : C.toModelB.toModelC = C := by
  obtain ⟨⟨B, d, r⟩, ax⟩ := C
  have hd : (fun p ↦ B.desig (B.partMat p)) = d := funext ax.desig_partMat
  have hr : (fun p ↦ B.dens (B.partMat p)) = r := funext ax.dens_partMat
  subst hd hr
  rfl

namespace ModelC

/-- A model of the extension is isomorphic, by identities, to the extension of its reduct to
`𝕋_B`. -/
def isoExtendForgetB (C : ModelC) : C ≅ ModelB.extend.obj (forgetB.obj C) where
  hom :=
    { toHom := PreModelB.Hom.id C.toPreModelB
      matDesig := C.ax.desig_partMat
      matDensity := C.ax.dens_partMat }
  inv :=
    { toHom := PreModelB.Hom.id C.toPreModelB
      matDesig := fun p ↦ (C.ax.desig_partMat p).symm
      matDensity := fun p ↦ (C.ax.dens_partMat p).symm }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- **Appendix A, the `𝕋_B` side.** Forgetting `mat_desig` and `mat_density` is an equivalence
between the models of the extension and the models of `𝕋_B`, with inverse `ModelB.extend`. -/
def equivB : ModelC ≌ ModelB :=
  CategoryTheory.Equivalence.mk forgetB ModelB.extend
    (NatIso.ofComponents isoExtendForgetB fun _ ↦ rfl)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl)

instance forgetB_isEquivalence : forgetB.IsEquivalence := equivB.isEquivalence_functor

/-- The reduct to `𝕋_A` is the flattening of the reduct to `𝕋_B`, up to the identities: on the
extension, `mat_desig` and `mat_density` are the composites of step 1. -/
def forgetAIso : forgetA ≅ forgetB ⋙ flatten :=
  NatIso.ofComponents
    (fun C ↦
      { hom :=
          { part := fun p ↦ p
            str := fun s ↦ s
            re := fun r ↦ r
            pid := fun _ ↦ rfl
            pname := fun _ ↦ rfl
            matDesig := C.ax.desig_partMat
            manuf := fun _ ↦ rfl
            matDensity := C.ax.dens_partMat
            mass := fun _ ↦ rfl }
        inv :=
          { part := fun p ↦ p
            str := fun s ↦ s
            re := fun r ↦ r
            pid := fun _ ↦ rfl
            pname := fun _ ↦ rfl
            matDesig := fun p ↦ (C.ax.desig_partMat p).symm
            manuf := fun _ ↦ rfl
            matDensity := fun p ↦ (C.ax.dens_partMat p).symm
            mass := fun _ ↦ rfl }
        hom_inv_id := rfl
        inv_hom_id := rfl })
    fun _ ↦ rfl

/-- **Appendix A, the `𝕋_A` side.** Forgetting `Material`, `part_mat`, `designation` and
`density` is an equivalence between the models of the extension and the models of `𝕋_A`: every
model of `𝕋_A` extends, and uniquely up to a unique isomorphism over it. -/
instance forgetA_isEquivalence : forgetA.IsEquivalence :=
  Functor.isEquivalence_of_iso forgetAIso.symm

/-- **Appendix A, the common definitional extension, in `Set`.** The models of the extension are
equivalent to those of `𝕋_A`, by the reduct. -/
noncomputable def equivA : ModelC ≌ ModelA := forgetA.asEquivalence

end ModelC

namespace ModelA

/-- A model of `𝕋_A` extended by `Material`, defined as the image of `mat_desig` (Appendix A,
"on the `𝕋_A` side"): `designation` the inclusion, `part_mat` the corestriction, `density` the
density of any part with that designation; `mat_desig` and `mat_density` are kept. -/
noncomputable def toModelC (N : ModelA) : ModelC where
  toPreModelB := N.granularize.toPreModelB
  matDesig := N.matDesig
  matDensity := N.matDensity
  ax := ⟨N.granularize.inj, N.granularize.surj, fun _ ↦ rfl,
    fun p ↦ N.gDens_eq p ⟨N.matDesig p, p, rfl⟩ rfl⟩

/-- The extension functor on the `𝕋_A` side. -/
noncomputable def extend : ModelA ⥤ ModelC where
  obj := toModelC
  map f :=
    { toHom := PaviotBridges.Paviot2026.granularize.map f
      matDesig := f.matDesig
      matDensity := f.matDensity }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The `𝕋_A` reduct of the extension of a model of `𝕋_A` is that model. -/
theorem toModelC_toModelA (N : ModelA) : N.toModelC.toModelA = N := rfl

/-- `ModelA.extend` is a section of the reduct, so a quasi-inverse of `ModelC.forgetA`. -/
def extendForgetAIso : extend ⋙ ModelC.forgetA ≅ 𝟭 ModelA :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

/-- On the `𝕋_B` reduct, the extension on the `𝕋_A` side is the granularization. -/
theorem extend_comp_forgetB :
    extend ⋙ ModelC.forgetB = PaviotBridges.Paviot2026.granularize := rfl

end ModelA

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
if and only if they satisfy the functional dependency. The table is the granularization of the
structure whose string attributes are all `matDesig` and whose real attributes are all
`matDensity`. -/
theorem exists_normalization_iff {P S R : Type} (matDesig : P → S) (matDensity : P → R) :
    (∃ (Mt : Type) (partMat : P → Mt) (desig : Mt → S) (dens : Mt → R),
        Function.Injective desig ∧ Function.Surjective partMat ∧
        (∀ p, desig (partMat p) = matDesig p) ∧ ∀ p, dens (partMat p) = matDensity p) ↔
      ∀ p q, matDesig p = matDesig q → matDensity p = matDensity q := by
  constructor
  · rintro ⟨Mt, partMat, desig, dens, hinj, -, hd, hr⟩ p q h
    rw [← hr, ← hr, hinj ((hd p).trans (h.trans (hd q).symm))]
  · intro h
    let N : ModelA :=
      ⟨⟨P, S, R, matDesig, matDesig, matDesig, matDesig, matDensity, matDensity⟩, h⟩
    exact ⟨N.GMat, N.granularize.partMat, N.granularize.desig, N.granularize.dens,
      N.granularize.inj, N.granularize.surj, fun _ ↦ rfl,
      fun p ↦ N.gDens_eq p ⟨matDesig p, p, rfl⟩ rfl⟩

/-- **Appendix A, step 3(b), unbundled.** With injective designations and every material used,
the materials are in bijection with the designations that occur: `ModelB.toGMat` for the model
of `𝕋_B` whose string attributes are all `designation ∘ part_mat`. -/
theorem exists_equiv_range {P Mt S : Type} (partMat : P → Mt) (desig : Mt → S)
    (hinj : Function.Injective desig) (hsurj : Function.Surjective partMat) :
    ∃ e : Mt ≃ Set.range (fun p ↦ desig (partMat p)), ∀ m, (e m : S) = desig m := by
  let M : ModelB :=
    ⟨⟨P, Mt, S, Unit, fun p ↦ desig (partMat p), fun p ↦ desig (partMat p),
      fun p ↦ desig (partMat p), partMat, fun _ ↦ (), desig, fun _ ↦ ()⟩, hinj, hsurj⟩
  exact ⟨⟨M.toGMat, M.ofGMat, M.ofGMat_toGMat, M.toGMat_ofGMat⟩, fun _ ↦ rfl⟩

end PaviotBridges.Paviot2026
