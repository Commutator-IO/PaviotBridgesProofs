/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib

/-!
# Proposition 5.1 beyond `Set`

The Part–Material theories of Section 5 of arXiv:2612.25357v1, interpreted in an arbitrary
category `C`. A sort is an object, a function symbol a morphism, and a homomorphism of models one
morphism per sort commuting with every function symbol. The axioms are read with generalised
elements, which is their meaning in the internal logic:

* the FD of `𝕋_A` holds when any two generalised parts `x y : Z ⟶ Part` with the same
  designation have the same density (`PreModelA.FD`);
* injectivity of `designation` is `Mono desig`;
* surjectivity of `part_mat` (`⊤ ⊢ ∃ p, part_mat p = m`) is `EffectiveEpi partMat`: `partMat` is
  the coequaliser of its kernel pair, the meaning of a cover in a regular category or a topos.

The one hypothesis on `C` is that every morphism factors as an effective epimorphism followed
by a monomorphism (`HasEffectiveEpiMonoFactorisations`). Every regular category has such
factorisations (instance below, from Mathlib's `Regular`), and so does `Type`. Toposes of sheaves
on a small site have them too: `Classifying.hasEffectiveEpiMonoFactorisations_sheaf`, through
lean-pool's `regular_sheaf`, which this file does not import.

## Main statements

* `fd_iff_exists_factor`: the FD holds exactly when the density factors through the image of
  the designation, which is the step of Appendix A that is stated with elements.
* `exists_iso_flatten_iff`: a structure of the signature of `𝕋_A` is isomorphic to a flattened
  model of `𝕋_B` if and only if it satisfies the FD (the restoring axiom of Section 5.2.4).
* `flatten_isEquivalence`, `nonempty_equivalence`: Proposition 5.1 in `C`.
* `fd_of_restoring`, `of_fd_of_flatten`: among iso-closed conditions on structures of `𝕋_{A'}`,
  the FD is the largest one all of whose models come from `𝕋_B`, and the smallest one satisfied by
  every flattening (the model-theoretic content of "minimal restoring extension").
* `PreModelA.mapFunctor`, `PreModelB.mapFunctor`, `PreModelB.flattenMapIso`, `PreModelA.FD.map`,
  `ModelB.map`: a functor acts on structures, flattening commutes with it, and functors
  preserving the relevant limits and epimorphisms (such as the inverse image of a geometric
  morphism) preserve the FD and the models of `𝕋_B`.
-/

@[expose] public section

namespace PaviotBridges.Paviot2026.Categorical

open CategoryTheory Limits

universe w v u

/-- Every morphism factors as an effective epimorphism followed by a monomorphism. -/
class HasEffectiveEpiMonoFactorisations (C : Type u) [Category.{v} C] : Prop where
  exists_fac : ∀ {X Y : C} (f : X ⟶ Y), ∃ (I : C) (e : X ⟶ I) (m : I ⟶ Y),
    EffectiveEpi e ∧ Mono m ∧ e ≫ m = f

instance (priority := 100) {C : Type u} [Category.{v} C] [Regular C] :
    HasEffectiveEpiMonoFactorisations C where
  exists_fac f := ⟨_, (Regular.strongEpiMonoFactorisation f).e,
    (Regular.strongEpiMonoFactorisation f).m, inferInstance, inferInstance,
    (Regular.strongEpiMonoFactorisation f).fac⟩

instance : HasEffectiveEpiMonoFactorisations (Type w) where
  exists_fac {X Y} f := by
    let g : X → Y := fun x ↦ f x
    let e : X ⟶ ↥(Set.range g) := TypeCat.ofHom (Set.rangeFactorization g)
    let m : ↥(Set.range g) ⟶ Y := TypeCat.ofHom Subtype.val
    have : Epi e := (epi_iff_surjective e).2 Set.rangeFactorization_surjective
    have : IsRegularEpi e := IsRegularEpiCategory.regularEpiOfEpi e
    exact ⟨↥(Set.range g), e, m, inferInstance, (mono_iff_injective m).2 Subtype.val_injective,
      ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩

variable {C : Type u} [Category.{v} C]

/-! ## The signature of `𝕋_A` -/

/-- A structure for the signature of `𝕋_A` in `C`. -/
structure PreModelA (C : Type u) [Category.{v} C] where
  /-- The sort of parts. -/
  Part : C
  /-- The sort of strings. -/
  Str : C
  /-- The sort of reals. -/
  Re : C
  /-- Part identifier. -/
  pid : Part ⟶ Str
  /-- Part name. -/
  pname : Part ⟶ Str
  /-- Material designation, inlined in the part. -/
  matDesig : Part ⟶ Str
  /-- Manufacturer. -/
  manuf : Part ⟶ Str
  /-- Material density, inlined in the part. -/
  matDensity : Part ⟶ Re
  /-- Mass. -/
  mass : Part ⟶ Re

namespace PreModelA

/-- The functional dependency, with generalised elements. -/
def FD (N : PreModelA C) : Prop :=
  ∀ ⦃Z : C⦄ (x y : Z ⟶ N.Part), x ≫ N.matDesig = y ≫ N.matDesig →
    x ≫ N.matDensity = y ≫ N.matDensity

/-- A homomorphism of structures of the signature of `𝕋_A`. -/
@[ext]
structure Hom (N N' : PreModelA C) where
  /-- The map on parts. -/
  part : N.Part ⟶ N'.Part
  /-- The map on strings. -/
  str : N.Str ⟶ N'.Str
  /-- The map on reals. -/
  re : N.Re ⟶ N'.Re
  pid : part ≫ N'.pid = N.pid ≫ str
  pname : part ≫ N'.pname = N.pname ≫ str
  matDesig : part ≫ N'.matDesig = N.matDesig ≫ str
  manuf : part ≫ N'.manuf = N.manuf ≫ str
  matDensity : part ≫ N'.matDensity = N.matDensity ≫ re
  mass : part ≫ N'.mass = N.mass ≫ re

/-- The identity homomorphism. -/
def Hom.id (N : PreModelA C) : Hom N N where
  part := 𝟙 _
  str := 𝟙 _
  re := 𝟙 _
  pid := by simp
  pname := by simp
  matDesig := by simp
  manuf := by simp
  matDensity := by simp
  mass := by simp

/-- Composition of homomorphisms. -/
def Hom.comp {N N' N'' : PreModelA C} (f : Hom N N') (g : Hom N' N'') : Hom N N'' where
  part := f.part ≫ g.part
  str := f.str ≫ g.str
  re := f.re ≫ g.re
  pid := by simp only [Category.assoc, g.pid, reassoc_of% f.pid]
  pname := by simp only [Category.assoc, g.pname, reassoc_of% f.pname]
  matDesig := by simp only [Category.assoc, g.matDesig, reassoc_of% f.matDesig]
  manuf := by simp only [Category.assoc, g.manuf, reassoc_of% f.manuf]
  matDensity := by simp only [Category.assoc, g.matDensity, reassoc_of% f.matDensity]
  mass := by simp only [Category.assoc, g.mass, reassoc_of% f.mass]

instance : Category.{v} (PreModelA C) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The FD is invariant under isomorphism. -/
theorem FD.of_iso {A B : PreModelA C} (e : A ≅ B) (h : A.FD) : B.FD := by
  intro Z x y hxy
  have hre : e.inv.re ≫ e.hom.re = 𝟙 _ := congrArg Hom.re e.inv_hom_id
  have key := h (x ≫ e.inv.part) (y ≫ e.inv.part) (by
    rw [Category.assoc, Category.assoc, e.inv.matDesig, reassoc_of% hxy])
  rw [Category.assoc, Category.assoc, e.inv.matDensity] at key
  have := congrArg (fun φ ↦ φ ≫ e.hom.re) key
  simpa only [Category.assoc, hre, Category.comp_id] using this

/-- **Appendix A, step 2, in `C`.** If the designation factors as an effective epimorphism `e`
followed by a monomorphism `m` (its image), the FD holds exactly when the density factors through
`e`: the FD is the condition for the density of a material to be well defined. -/
theorem fd_iff_exists_factor {N : PreModelA C} {I : C} (e : N.Part ⟶ I) (m : I ⟶ N.Str)
    [EffectiveEpi e] [Mono m] (hfac : e ≫ m = N.matDesig) :
    N.FD ↔ ∃ d : I ⟶ N.Re, e ≫ d = N.matDensity := by
  constructor
  · intro h
    refine ⟨EffectiveEpi.desc e N.matDensity fun g₁ g₂ hg ↦ h g₁ g₂ ?_, EffectiveEpi.fac e _ _⟩
    rw [← hfac, reassoc_of% hg]
  · rintro ⟨d, hd⟩ Z x y hxy
    have hxe : x ≫ e = y ≫ e := (cancel_mono m).1 (by
      rw [Category.assoc, Category.assoc, hfac]
      exact hxy)
    rw [← hd, reassoc_of% hxe]

end PreModelA

/-- A model of `𝕋_A` in `C`. -/
structure ModelA (C : Type u) [Category.{v} C] extends PreModelA C where
  fd : toPreModelA.FD

instance : Category.{v} (ModelA C) where
  Hom N N' := PreModelA.Hom N.toPreModelA N'.toPreModelA
  id N := PreModelA.Hom.id N.toPreModelA
  comp f g := PreModelA.Hom.comp f g
  id_comp _ := PreModelA.Hom.ext (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
  comp_id _ := PreModelA.Hom.ext (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ :=
    PreModelA.Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _) (Category.assoc _ _ _)

/-! ## The signature of `𝕋_B` -/

/-- A structure for the signature of `𝕋_B` in `C`. -/
structure PreModelB (C : Type u) [Category.{v} C] where
  /-- The sort of parts. -/
  Part : C
  /-- The sort of materials. -/
  Mat : C
  /-- The sort of strings. -/
  Str : C
  /-- The sort of reals. -/
  Re : C
  /-- Part identifier. -/
  pid : Part ⟶ Str
  /-- Part name. -/
  pname : Part ⟶ Str
  /-- Manufacturer. -/
  manuf : Part ⟶ Str
  /-- Mass. -/
  mass : Part ⟶ Re
  /-- The material of a part. -/
  partMat : Part ⟶ Mat
  /-- Material designation. -/
  desig : Mat ⟶ Str
  /-- Material density. -/
  dens : Mat ⟶ Re

namespace PreModelB

/-- A homomorphism of structures of the signature of `𝕋_B`. -/
@[ext]
structure Hom (M M' : PreModelB C) where
  /-- The map on parts. -/
  part : M.Part ⟶ M'.Part
  /-- The map on materials. -/
  mat : M.Mat ⟶ M'.Mat
  /-- The map on strings. -/
  str : M.Str ⟶ M'.Str
  /-- The map on reals. -/
  re : M.Re ⟶ M'.Re
  pid : part ≫ M'.pid = M.pid ≫ str
  pname : part ≫ M'.pname = M.pname ≫ str
  manuf : part ≫ M'.manuf = M.manuf ≫ str
  mass : part ≫ M'.mass = M.mass ≫ re
  partMat : part ≫ M'.partMat = M.partMat ≫ mat
  desig : mat ≫ M'.desig = M.desig ≫ str
  dens : mat ≫ M'.dens = M.dens ≫ re

/-- The identity homomorphism. -/
def Hom.id (M : PreModelB C) : Hom M M where
  part := 𝟙 _
  mat := 𝟙 _
  str := 𝟙 _
  re := 𝟙 _
  pid := by simp
  pname := by simp
  manuf := by simp
  mass := by simp
  partMat := by simp
  desig := by simp
  dens := by simp

/-- Composition of homomorphisms. -/
def Hom.comp {M M' M'' : PreModelB C} (f : Hom M M') (g : Hom M' M'') : Hom M M'' where
  part := f.part ≫ g.part
  mat := f.mat ≫ g.mat
  str := f.str ≫ g.str
  re := f.re ≫ g.re
  pid := by simp only [Category.assoc, g.pid, reassoc_of% f.pid]
  pname := by simp only [Category.assoc, g.pname, reassoc_of% f.pname]
  manuf := by simp only [Category.assoc, g.manuf, reassoc_of% f.manuf]
  mass := by simp only [Category.assoc, g.mass, reassoc_of% f.mass]
  partMat := by simp only [Category.assoc, g.partMat, reassoc_of% f.partMat]
  desig := by simp only [Category.assoc, g.desig, reassoc_of% f.desig]
  dens := by simp only [Category.assoc, g.dens, reassoc_of% f.dens]

instance : Category.{v} (PreModelB C) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
    (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
    (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _) (Category.assoc _ _ _)
    (Category.assoc _ _ _)

/-- The flattening of a structure of `𝕋_B` (the paper's `F` on objects): the designation and the
density of a part are those of its material. -/
def flatten (M : PreModelB C) : PreModelA C where
  Part := M.Part
  Str := M.Str
  Re := M.Re
  pid := M.pid
  pname := M.pname
  matDesig := M.partMat ≫ M.desig
  manuf := M.manuf
  matDensity := M.partMat ≫ M.dens
  mass := M.mass

/-- The flattening of a homomorphism (the paper's `F` on morphisms). -/
def Hom.flatten {M M' : PreModelB C} (f : Hom M M') : PreModelA.Hom M.flatten M'.flatten where
  part := f.part
  str := f.str
  re := f.re
  pid := f.pid
  pname := f.pname
  matDesig := by
    change f.part ≫ M'.partMat ≫ M'.desig = (M.partMat ≫ M.desig) ≫ f.str
    simp only [Category.assoc, reassoc_of% f.partMat, f.desig]
  manuf := f.manuf
  matDensity := by
    change f.part ≫ M'.partMat ≫ M'.dens = (M.partMat ≫ M.dens) ≫ f.re
    simp only [Category.assoc, reassoc_of% f.partMat, f.dens]
  mass := f.mass

/-- **Appendix A, step 1, in `C`.** With `designation` mono, the flattening satisfies the FD. -/
theorem fd_flatten (M : PreModelB C) [Mono M.desig] : M.flatten.FD := by
  change ∀ ⦃Z : C⦄ (x y : Z ⟶ M.Part), x ≫ M.partMat ≫ M.desig = y ≫ M.partMat ≫ M.desig →
    x ≫ M.partMat ≫ M.dens = y ≫ M.partMat ≫ M.dens
  intro Z x y hxy
  have hxy' : (x ≫ M.partMat) ≫ M.desig = (y ≫ M.partMat) ≫ M.desig :=
    (Category.assoc _ _ _).trans (hxy.trans (Category.assoc _ _ _).symm)
  have h := (cancel_mono M.desig).1 hxy'
  rw [reassoc_of% h]

end PreModelB

/-- A model of `𝕋_B` in `C`: injective designations, every material used. -/
structure ModelB (C : Type u) [Category.{v} C] extends PreModelB C where
  /-- `designation` is injective. -/
  desig_mono : Mono toPreModelB.desig
  /-- `part_mat` is surjective, as a cover. -/
  partMat_effectiveEpi : EffectiveEpi toPreModelB.partMat

instance : Category.{v} (ModelB C) where
  Hom M M' := PreModelB.Hom M.toPreModelB M'.toPreModelB
  id M := PreModelB.Hom.id M.toPreModelB
  comp f g := PreModelB.Hom.comp f g
  id_comp _ := PreModelB.Hom.ext (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
    (Category.id_comp _)
  comp_id _ := PreModelB.Hom.ext (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
    (Category.comp_id _)
  assoc _ _ _ := PreModelB.Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)
    (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The flattening functor `F : 𝕋_B-Mod(C) ⥤ 𝕋_A-Mod(C)`. -/
def flatten : ModelB C ⥤ ModelA C where
  obj M :=
    { toPreModelA := M.toPreModelB.flatten
      fd := haveI := M.desig_mono; M.toPreModelB.fd_flatten }
  map f := PreModelB.Hom.flatten f
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (flatten (C := C)).Faithful where
  map_injective {M M'} {f g} h := by
    have := M.partMat_effectiveEpi
    have hpart : f.part = g.part := congrArg PreModelA.Hom.part h
    have hstr : f.str = g.str := congrArg PreModelA.Hom.str h
    have hre : f.re = g.re := congrArg PreModelA.Hom.re h
    have hmat : f.mat = g.mat := (cancel_epi M.partMat).1 (by
      rw [← f.partMat, ← g.partMat, hpart])
    exact PreModelB.Hom.ext hpart hmat hstr hre

instance : (flatten (C := C)).Full where
  map_surjective {M M'} g := by
    have := M.partMat_effectiveEpi
    have := M'.desig_mono
    let gp : M.Part ⟶ M'.Part := g.part
    let gs : M.Str ⟶ M'.Str := g.str
    let gr : M.Re ⟶ M'.Re := g.re
    have hg : gp ≫ M'.partMat ≫ M'.desig = M.partMat ≫ M.desig ≫ gs :=
      (g.matDesig : gp ≫ M'.partMat ≫ M'.desig = (M.partMat ≫ M.desig) ≫ gs).trans
        (Category.assoc _ _ _)
    have hd : gp ≫ M'.partMat ≫ M'.dens = M.partMat ≫ M.dens ≫ gr :=
      (g.matDensity : gp ≫ M'.partMat ≫ M'.dens = (M.partMat ≫ M.dens) ≫ gr).trans
        (Category.assoc _ _ _)
    have hcompat : ∀ {Z : C} (g₁ g₂ : Z ⟶ M.Part), g₁ ≫ M.partMat = g₂ ≫ M.partMat →
        g₁ ≫ gp ≫ M'.partMat = g₂ ≫ gp ≫ M'.partMat := by
      intro Z g₁ g₂ he
      apply (cancel_mono M'.desig).1
      simp only [Category.assoc, hg]
      rw [reassoc_of% he]
    let mat := EffectiveEpi.desc M.partMat (gp ≫ M'.partMat) hcompat
    have hfac : M.partMat ≫ mat = gp ≫ M'.partMat := EffectiveEpi.fac _ _ _
    let f : PreModelB.Hom M.toPreModelB M'.toPreModelB :=
      { part := gp
        mat := mat
        str := gs
        re := gr
        pid := g.pid
        pname := g.pname
        manuf := g.manuf
        mass := g.mass
        partMat := hfac.symm
        desig := (cancel_epi M.partMat).1 (by rw [reassoc_of% hfac, hg])
        dens := (cancel_epi M.partMat).1 (by rw [reassoc_of% hfac, hd]) }
    exact ⟨f, PreModelA.Hom.ext rfl rfl rfl⟩

/-- A flattening is isomorphic to `N` only if `N` satisfies the FD. -/
theorem fd_of_iso_flatten {N : PreModelA C} (M : ModelB C) (e : M.toPreModelB.flatten ≅ N) :
    N.FD :=
  haveI := M.desig_mono
  PreModelA.FD.of_iso e M.toPreModelB.fd_flatten

/-- Every structure satisfying the FD is isomorphic to a flattened model (`G` on objects, with
the image of the designation as the sort of materials). -/
theorem exists_iso_flatten_of_fd [HasEffectiveEpiMonoFactorisations C] {N : PreModelA C}
    (h : N.FD) : ∃ M : ModelB C, Nonempty (M.toPreModelB.flatten ≅ N) := by
  obtain ⟨I, e, m, he, hm, hfac⟩ := HasEffectiveEpiMonoFactorisations.exists_fac N.matDesig
  obtain ⟨d, hd⟩ := (PreModelA.fd_iff_exists_factor e m hfac).1 h
  let M : ModelB C :=
    { Part := N.Part
      Mat := I
      Str := N.Str
      Re := N.Re
      pid := N.pid
      pname := N.pname
      manuf := N.manuf
      mass := N.mass
      partMat := e
      desig := m
      dens := d
      desig_mono := hm
      partMat_effectiveEpi := he }
  have idc : ∀ {X Y : C} (φ : X ⟶ Y), 𝟙 X ≫ φ = φ ≫ 𝟙 Y := fun _ ↦
    (Category.id_comp _).trans (Category.comp_id _).symm
  let hom : PreModelA.Hom M.toPreModelB.flatten N :=
    { part := 𝟙 _
      str := 𝟙 _
      re := 𝟙 _
      pid := idc _
      pname := idc _
      matDesig := (Category.id_comp _).trans (hfac.symm.trans (Category.comp_id _).symm)
      manuf := idc _
      matDensity := (Category.id_comp _).trans (hd.symm.trans (Category.comp_id _).symm)
      mass := idc _ }
  let inv : PreModelA.Hom N M.toPreModelB.flatten :=
    { part := 𝟙 _
      str := 𝟙 _
      re := 𝟙 _
      pid := idc _
      pname := idc _
      matDesig := (Category.id_comp _).trans (hfac.trans (Category.comp_id _).symm)
      manuf := idc _
      matDensity := (Category.id_comp _).trans (hd.trans (Category.comp_id _).symm)
      mass := idc _ }
  exact ⟨M, ⟨{ hom := hom
               inv := inv
               hom_inv_id := PreModelA.Hom.ext (Category.id_comp _) (Category.id_comp _)
                 (Category.id_comp _)
               inv_hom_id := PreModelA.Hom.ext (Category.id_comp _) (Category.id_comp _)
                 (Category.id_comp _) }⟩⟩

/-- **Section 5.2.4 in `C`, the restoring axiom.** A structure of the signature of `𝕋_A` is
isomorphic to the flattening of a model of `𝕋_B` if and only if it satisfies the FD. -/
theorem exists_iso_flatten_iff [HasEffectiveEpiMonoFactorisations C] (N : PreModelA C) :
    (∃ M : ModelB C, Nonempty (M.toPreModelB.flatten ≅ N)) ↔ N.FD :=
  ⟨fun ⟨M, ⟨e⟩⟩ ↦ fd_of_iso_flatten M e, exists_iso_flatten_of_fd⟩

instance [HasEffectiveEpiMonoFactorisations C] : (flatten (C := C)).EssSurj where
  mem_essImage N := by
    obtain ⟨M, ⟨e⟩⟩ := exists_iso_flatten_of_fd N.fd
    exact ⟨M, ⟨⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩⟩

/-- **Proposition 5.1 in `C`.** In a category with effective-epi/mono factorisations (every
regular category, `Type`), flattening is an equivalence between the categories of models of `𝕋_B`
and of `𝕋_A`. -/
instance flatten_isEquivalence [HasEffectiveEpiMonoFactorisations C] :
    (flatten (C := C)).IsEquivalence where

/-- **Proposition 5.1 in `C`**, as an equivalence of categories. -/
theorem nonempty_equivalence [HasEffectiveEpiMonoFactorisations C] :
    Nonempty (ModelB C ≌ ModelA C) :=
  ⟨(flatten (C := C)).asEquivalence⟩

/-! ## The FD as the minimal restoring condition -/

/-- Any condition on structures of `𝕋_{A'}` whose models all come from `𝕋_B` implies the FD. -/
theorem fd_of_restoring (P : PreModelA C → Prop)
    (hP : ∀ N, P N → ∃ M : ModelB C, Nonempty (M.toPreModelB.flatten ≅ N))
    {N : PreModelA C} (hN : P N) : N.FD := by
  obtain ⟨M, ⟨e⟩⟩ := hP N hN
  exact fd_of_iso_flatten M e

/-- Any iso-closed condition satisfied by every flattened model of `𝕋_B` follows from the FD.
With `fd_of_restoring`, the FD is the only iso-closed condition whose models are exactly the
structures that come from `𝕋_B`. -/
theorem of_fd_of_flatten [HasEffectiveEpiMonoFactorisations C] (P : PreModelA C → Prop)
    (hiso : ∀ {N N' : PreModelA C}, (N ≅ N') → P N → P N')
    (hflat : ∀ M : ModelB C, P M.toPreModelB.flatten) {N : PreModelA C} (hN : N.FD) : P N := by
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_flatten_of_fd hN
  exact hiso e (hflat M)

/-! ## Images under a functor

A functor `F : C ⥤ D` sends structures of `𝕋_{A'}` and of `𝕋_B` in `C` to structures in `D`,
sort by sort and attribute by attribute. Flattening commutes with it. A functor preserving
pullbacks preserves the FD; one preserving monomorphisms and epimorphisms, into a category where
every epimorphism is regular (a topos), sends models of `𝕋_B` to models of `𝕋_B`. The inverse
image of a geometric morphism is such a functor.
-/

section Map

universe v' u'

variable {D : Type u'} [Category.{v'} D] (F : C ⥤ D)

/-- A functor maps commutative squares to commutative squares. -/
theorem map_comm {W X Y Z : C} {a : W ⟶ X} {b : X ⟶ Z} {c : W ⟶ Y} {d : Y ⟶ Z}
    (h : a ≫ b = c ≫ d) : F.map a ≫ F.map b = F.map c ≫ F.map d := by
  rw [← F.map_comp, h, F.map_comp]

namespace PreModelA

/-- The image of a structure of `𝕋_{A'}` under a functor. -/
def map (N : PreModelA C) : PreModelA D where
  Part := F.obj N.Part
  Str := F.obj N.Str
  Re := F.obj N.Re
  pid := F.map N.pid
  pname := F.map N.pname
  matDesig := F.map N.matDesig
  manuf := F.map N.manuf
  matDensity := F.map N.matDensity
  mass := F.map N.mass

/-- The image of a homomorphism under a functor. -/
def Hom.map {N N' : PreModelA C} (f : Hom N N') : Hom (N.map F) (N'.map F) where
  part := F.map f.part
  str := F.map f.str
  re := F.map f.re
  pid := map_comm F f.pid
  pname := map_comm F f.pname
  matDesig := map_comm F f.matDesig
  manuf := map_comm F f.manuf
  matDensity := map_comm F f.matDensity
  mass := map_comm F f.mass

/-- The image under a functor, as a functor between the categories of structures. -/
@[simps]
def mapFunctor : PreModelA C ⥤ PreModelA D where
  obj N := N.map F
  map f := Hom.map F f
  map_id _ := Hom.ext (F.map_id _) (F.map_id _) (F.map_id _)
  map_comp _ _ := Hom.ext (F.map_comp _ _) (F.map_comp _ _) (F.map_comp _ _)

/-- A functor preserving pullbacks preserves the FD. -/
theorem FD.map [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan F] {N : PreModelA C}
    (h : N.FD) : (N.map F).FD := by
  intro Z x y hxy
  have hP := (IsPullback.of_hasPullback N.matDesig N.matDesig).map F
  have hfd : pullback.fst N.matDesig N.matDesig ≫ N.matDensity =
      pullback.snd N.matDesig N.matDesig ≫ N.matDensity :=
    h _ _ pullback.condition
  change x ≫ F.map N.matDensity = y ≫ F.map N.matDensity
  have h1 := hP.lift_fst x y hxy
  have h2 := hP.lift_snd x y hxy
  calc x ≫ F.map N.matDensity
      = hP.lift x y hxy ≫ F.map (pullback.fst N.matDesig N.matDesig ≫ N.matDensity) := by
        rw [F.map_comp, ← Category.assoc, h1]
        rfl
    _ = hP.lift x y hxy ≫ F.map (pullback.snd N.matDesig N.matDesig ≫ N.matDensity) := by
        rw [hfd]
    _ = y ≫ F.map N.matDensity := by
        rw [F.map_comp, ← Category.assoc, h2]
        rfl

end PreModelA

/-- The image of a model of `𝕋_A` under a functor preserving pullbacks. -/
def ModelA.map [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan F] (N : ModelA C) :
    ModelA D where
  toPreModelA := N.toPreModelA.map F
  fd := N.fd.map F

namespace PreModelB

/-- The image of a structure of `𝕋_B` under a functor. -/
def map (M : PreModelB C) : PreModelB D where
  Part := F.obj M.Part
  Mat := F.obj M.Mat
  Str := F.obj M.Str
  Re := F.obj M.Re
  pid := F.map M.pid
  pname := F.map M.pname
  manuf := F.map M.manuf
  mass := F.map M.mass
  partMat := F.map M.partMat
  desig := F.map M.desig
  dens := F.map M.dens

/-- The image of a homomorphism under a functor. -/
def Hom.map {M M' : PreModelB C} (f : Hom M M') : Hom (M.map F) (M'.map F) where
  part := F.map f.part
  mat := F.map f.mat
  str := F.map f.str
  re := F.map f.re
  pid := map_comm F f.pid
  pname := map_comm F f.pname
  manuf := map_comm F f.manuf
  mass := map_comm F f.mass
  partMat := map_comm F f.partMat
  desig := map_comm F f.desig
  dens := map_comm F f.dens

/-- The image under a functor, as a functor between the categories of structures. -/
@[simps]
def mapFunctor : PreModelB C ⥤ PreModelB D where
  obj M := M.map F
  map f := Hom.map F f
  map_id _ := Hom.ext (F.map_id _) (F.map_id _) (F.map_id _) (F.map_id _)
  map_comp _ _ := Hom.ext (F.map_comp _ _) (F.map_comp _ _) (F.map_comp _ _) (F.map_comp _ _)

/-- **Flattening commutes with the image under a functor.** -/
def flattenMapIso (M : PreModelB C) : (M.map F).flatten ≅ M.flatten.map F where
  hom :=
    { part := 𝟙 _
      str := 𝟙 _
      re := 𝟙 _
      pid := (Category.id_comp _).trans (Category.comp_id _).symm
      pname := (Category.id_comp _).trans (Category.comp_id _).symm
      matDesig := (Category.id_comp _).trans ((F.map_comp _ _).trans (Category.comp_id _).symm)
      manuf := (Category.id_comp _).trans (Category.comp_id _).symm
      matDensity := (Category.id_comp _).trans ((F.map_comp _ _).trans (Category.comp_id _).symm)
      mass := (Category.id_comp _).trans (Category.comp_id _).symm }
  inv :=
    { part := 𝟙 _
      str := 𝟙 _
      re := 𝟙 _
      pid := (Category.id_comp _).trans (Category.comp_id _).symm
      pname := (Category.id_comp _).trans (Category.comp_id _).symm
      matDesig :=
        (Category.id_comp _).trans ((F.map_comp _ _).symm.trans (Category.comp_id _).symm)
      manuf := (Category.id_comp _).trans (Category.comp_id _).symm
      matDensity :=
        (Category.id_comp _).trans ((F.map_comp _ _).symm.trans (Category.comp_id _).symm)
      mass := (Category.id_comp _).trans (Category.comp_id _).symm }
  hom_inv_id := PreModelA.Hom.ext (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
  inv_hom_id := PreModelA.Hom.ext (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)

end PreModelB

/-- The image of a model of `𝕋_B` under a functor preserving monomorphisms and epimorphisms, into
a category where every epimorphism is regular: `designation` stays mono and `part_mat` stays an
effective epimorphism. -/
def ModelB.map [F.PreservesMonomorphisms] [F.PreservesEpimorphisms] [IsRegularEpiCategory D]
    (M : ModelB C) : ModelB D where
  toPreModelB := M.toPreModelB.map F
  desig_mono := by
    have := M.desig_mono
    change Mono (F.map M.desig)
    infer_instance
  partMat_effectiveEpi := by
    have := M.partMat_effectiveEpi
    change EffectiveEpi (F.map M.partMat)
    have : IsRegularEpi (F.map M.partMat) := IsRegularEpiCategory.regularEpiOfEpi _
    infer_instance

end Map

end PaviotBridges.Paviot2026.Categorical
