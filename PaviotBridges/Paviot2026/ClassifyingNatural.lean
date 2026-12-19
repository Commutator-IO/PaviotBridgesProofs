/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import PaviotBridges.Paviot2026.ClassifyingCongr

/-!
# The decodings commute with inverse images

The image of a many-sorted structure under a functor (`mapA`, `mapB`), and the decodings of
`Paviot2026.ClassifyingMorita` commuting with the inverse image of a geometric morphism between
topoi of sheaves: the sort `s` of `M.map F` is the image under `F` of the sort `s` of `M`
(lean-pool's `interp_map`), and the attributes follow.

## Main results

* `mapAIso`, `mapBIso`: the image under a functor respects isomorphisms;
* `flattenMapBIso`: flattening commutes with the image under a functor;
* `decodeA_map`, `decodeB_map`: `decodeA (M.map F) ≅ mapA F (decodeA M)`, and likewise
  for `𝕋_B`.
-/

@[expose] public section

namespace PaviotBridges.Paviot2026.ClassifyingMorita

open CategoryTheory CategoryTheory.Limits LeanPool.ClassifyingTopoi
  PaviotBridges.Paviot2026.Classifying

universe v v' u u'

/-! ## The image of a many-sorted structure under a functor -/

section Map

variable {E : Type u} [Category.{v} E] {E' : Type u'} [Category.{v'} E'] (F : E ⥤ E')

/-- A functor maps commutative squares to commutative squares. -/
theorem map_comm {W X Y Z : E} {a : W ⟶ X} {b : X ⟶ Z} {c : W ⟶ Y} {d : Y ⟶ Z}
    (h : a ≫ b = c ≫ d) : F.map a ≫ F.map b = F.map c ≫ F.map d := by
  rw [← F.map_comp, h, F.map_comp]

/-- The image of a structure of `𝕋_A` under a functor. -/
def mapA (N : Categorical.PreModelA E) : Categorical.PreModelA E' where
  Part := F.obj N.Part
  Str := F.obj N.Str
  Re := F.obj N.Re
  pid := F.map N.pid
  pname := F.map N.pname
  matDesig := F.map N.matDesig
  manuf := F.map N.manuf
  matDensity := F.map N.matDensity
  mass := F.map N.mass

/-- The image of a structure of `𝕋_B` under a functor. -/
def mapB (N : Categorical.PreModelB E) : Categorical.PreModelB E' where
  Part := F.obj N.Part
  Mat := F.obj N.Mat
  Str := F.obj N.Str
  Re := F.obj N.Re
  pid := F.map N.pid
  pname := F.map N.pname
  manuf := F.map N.manuf
  mass := F.map N.mass
  partMat := F.map N.partMat
  desig := F.map N.desig
  dens := F.map N.dens

/-- The image under a functor respects isomorphisms of structures of `𝕋_A`. -/
def mapAIso {N N' : Categorical.PreModelA E} (e : N ≅ N') : mapA F N ≅ mapA F N' :=
  isoMkA
    (F.mapIso ⟨Categorical.PreModelA.Hom.part e.hom, Categorical.PreModelA.Hom.part e.inv,
      congrArg Categorical.PreModelA.Hom.part e.hom_inv_id,
      congrArg Categorical.PreModelA.Hom.part e.inv_hom_id⟩)
    (F.mapIso ⟨Categorical.PreModelA.Hom.str e.hom, Categorical.PreModelA.Hom.str e.inv,
      congrArg Categorical.PreModelA.Hom.str e.hom_inv_id,
      congrArg Categorical.PreModelA.Hom.str e.inv_hom_id⟩)
    (F.mapIso ⟨Categorical.PreModelA.Hom.re e.hom, Categorical.PreModelA.Hom.re e.inv,
      congrArg Categorical.PreModelA.Hom.re e.hom_inv_id,
      congrArg Categorical.PreModelA.Hom.re e.inv_hom_id⟩)
    (map_comm F (Categorical.PreModelA.Hom.pid e.hom))
    (map_comm F (Categorical.PreModelA.Hom.pname e.hom))
    (map_comm F (Categorical.PreModelA.Hom.matDesig e.hom))
    (map_comm F (Categorical.PreModelA.Hom.manuf e.hom))
    (map_comm F (Categorical.PreModelA.Hom.matDensity e.hom))
    (map_comm F (Categorical.PreModelA.Hom.mass e.hom))

/-- The image under a functor respects isomorphisms of structures of `𝕋_B`. -/
def mapBIso {N N' : Categorical.PreModelB E} (e : N ≅ N') : mapB F N ≅ mapB F N' :=
  isoMkB
    (F.mapIso ⟨Categorical.PreModelB.Hom.part e.hom, Categorical.PreModelB.Hom.part e.inv,
      congrArg Categorical.PreModelB.Hom.part e.hom_inv_id,
      congrArg Categorical.PreModelB.Hom.part e.inv_hom_id⟩)
    (F.mapIso ⟨Categorical.PreModelB.Hom.mat e.hom, Categorical.PreModelB.Hom.mat e.inv,
      congrArg Categorical.PreModelB.Hom.mat e.hom_inv_id,
      congrArg Categorical.PreModelB.Hom.mat e.inv_hom_id⟩)
    (F.mapIso ⟨Categorical.PreModelB.Hom.str e.hom, Categorical.PreModelB.Hom.str e.inv,
      congrArg Categorical.PreModelB.Hom.str e.hom_inv_id,
      congrArg Categorical.PreModelB.Hom.str e.inv_hom_id⟩)
    (F.mapIso ⟨Categorical.PreModelB.Hom.re e.hom, Categorical.PreModelB.Hom.re e.inv,
      congrArg Categorical.PreModelB.Hom.re e.hom_inv_id,
      congrArg Categorical.PreModelB.Hom.re e.inv_hom_id⟩)
    (map_comm F (Categorical.PreModelB.Hom.pid e.hom))
    (map_comm F (Categorical.PreModelB.Hom.pname e.hom))
    (map_comm F (Categorical.PreModelB.Hom.manuf e.hom))
    (map_comm F (Categorical.PreModelB.Hom.mass e.hom))
    (map_comm F (Categorical.PreModelB.Hom.partMat e.hom))
    (map_comm F (Categorical.PreModelB.Hom.desig e.hom))
    (map_comm F (Categorical.PreModelB.Hom.dens e.hom))

/-- Flattening commutes with the image under a functor. -/
def flattenMapBIso (N : Categorical.PreModelB E) : (mapB F N).flatten ≅ mapA F N.flatten :=
  isoMkA (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans ((F.map_comp _ _).trans (Category.comp_id _).symm))
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans ((F.map_comp _ _).trans (Category.comp_id _).symm))
    ((Category.id_comp _).trans (Category.comp_id _).symm)

end Map

/-! ## The decodings commute with inverse images -/

section Sheaf

attribute [local instance high] Sheaf.instHasColimitsOfShape

variable {C C' : Type} [SmallCategory C] [SmallCategory C'] {J : GrothendieckTopology C}
  {K : GrothendieckTopology C'} (F : Sheaf J Type ⥤ Sheaf K Type) [PreservesFiniteLimits F]
  [F.IsLeftAdjoint]

section A

variable (M : CatStructure LA (Sheaf J Type))

/-- The sort `s` of `M.map F` is the image under `F` of the sort `s` of `M`. -/
theorem sortSubA_map (s : ASort) :
    sortSubA (M.map F) s = Subobject.mk
      (F.map (sortSubA M s).arrow ≫ piComparison F fun _ : Fin 1 => M.carrier) := by
  rw [← interp_isA_vA (M.map F) s, CatStructure.interp_map, interp_isA_vA M s]

/-- The sort `s` of `M.map F` is the image under `F` of the sort `s` of `M`. -/
noncomputable def mapSortIsoA (s : ASort) :
    (sortSubA (M.map F) s : Sheaf K Type) ≅ F.obj (sortSubA M s : Sheaf J Type) :=
  Subobject.isoOfEqMk _ _ (sortSubA_map F M s)

@[reassoc]
theorem mapSortIsoA_hom_comp (s : ASort) :
    (mapSortIsoA F M s).hom ≫ F.map (sortSubA M s).arrow ≫
        (piComparison F fun _ : Fin 1 => M.carrier) = (sortSubA (M.map F) s).arrow :=
  Subobject.ofLEMk_comp _

variable (h : M.IsModel TAPre)

theorem mapSortIsoA_attr (f : AFunc 1) :
    (mapSortIsoA F M .part).hom ≫ F.map (attrA M h f) =
      attrA (M.map F) (h.map F) f ≫ (mapSortIsoA F M f.target).hom := by
  have key : F.map (Pi.lift fun _ : Fin 1 => M.funMap (f : LA.Functions 1)) ≫
      (piComparison F fun _ : Fin 1 => M.carrier) =
        (piComparison F fun _ : Fin 1 => M.carrier) ≫
          Pi.lift fun _ : Fin 1 => (M.map F).funMap (f : LA.Functions 1) := by
    change _ = (piComparison F fun _ : Fin 1 => M.carrier) ≫ Pi.lift fun _ : Fin 1 =>
      inv (piComparison F fun _ : Fin 1 => M.carrier) ≫ F.map (M.funMap (f : LA.Functions 1))
    rw [CatStructure.map_piLift F (inv (piComparison F fun _ : Fin 1 => M.carrier))
      (fun _ : Fin 1 => M.funMap (f : LA.Functions 1)), IsIso.hom_inv_id_assoc]
  have hl : F.map (attrA M h f) ≫ F.map (sortSubA M f.target).arrow ≫
      (piComparison F fun _ : Fin 1 => M.carrier) = F.map (sortSubA M .part).arrow ≫
        (piComparison F fun _ : Fin 1 => M.carrier) ≫
          Pi.lift fun _ : Fin 1 => (M.map F).funMap (f : LA.Functions 1) := by
    rw [← F.map_comp_assoc, attrA_arrow M h f, F.map_comp_assoc, key]
  refine (cancel_mono (F.map (sortSubA M f.target).arrow ≫
    piComparison F fun _ : Fin 1 => M.carrier)).1 ?_
  simp only [Category.assoc]
  rw [hl, mapSortIsoA_hom_comp_assoc, mapSortIsoA_hom_comp, attrA_arrow (M.map F) (h.map F) f]

/-- **Decoding commutes with inverse images**, for `𝕋_A`. -/
noncomputable def decodeA_map : decodeA (M.map F) (h.map F) ≅ mapA F (decodeA M h) :=
  isoMkA (mapSortIsoA F M .part) (mapSortIsoA F M .str) (mapSortIsoA F M .re)
    (mapSortIsoA_attr F M h .pid) (mapSortIsoA_attr F M h .pname)
    (mapSortIsoA_attr F M h .matDesig) (mapSortIsoA_attr F M h .manuf)
    (mapSortIsoA_attr F M h .matDensity) (mapSortIsoA_attr F M h .mass)

end A

section B

variable (M : CatStructure LB (Sheaf J Type))

/-- The sort `s` of `M.map F` is the image under `F` of the sort `s` of `M`. -/
theorem sortSubB_map (s : BSort) :
    sortSubB (M.map F) s = Subobject.mk
      (F.map (sortSubB M s).arrow ≫ piComparison F fun _ : Fin 1 => M.carrier) := by
  rw [← interp_isB_vB (M.map F) s, CatStructure.interp_map, interp_isB_vB M s]

/-- The sort `s` of `M.map F` is the image under `F` of the sort `s` of `M`. -/
noncomputable def mapSortIsoB (s : BSort) :
    (sortSubB (M.map F) s : Sheaf K Type) ≅ F.obj (sortSubB M s : Sheaf J Type) :=
  Subobject.isoOfEqMk _ _ (sortSubB_map F M s)

@[reassoc]
theorem mapSortIsoB_hom_comp (s : BSort) :
    (mapSortIsoB F M s).hom ≫ F.map (sortSubB M s).arrow ≫
        (piComparison F fun _ : Fin 1 => M.carrier) = (sortSubB (M.map F) s).arrow :=
  Subobject.ofLEMk_comp _

variable (h : M.IsModel TB)

theorem mapSortIsoB_attr (f : BFunc 1) :
    (mapSortIsoB F M f.source).hom ≫ F.map (attrB M h f) =
      attrB (M.map F) (h.map F) f ≫ (mapSortIsoB F M f.target).hom := by
  have key : F.map (Pi.lift fun _ : Fin 1 => M.funMap (f : LB.Functions 1)) ≫
      (piComparison F fun _ : Fin 1 => M.carrier) =
        (piComparison F fun _ : Fin 1 => M.carrier) ≫
          Pi.lift fun _ : Fin 1 => (M.map F).funMap (f : LB.Functions 1) := by
    change _ = (piComparison F fun _ : Fin 1 => M.carrier) ≫ Pi.lift fun _ : Fin 1 =>
      inv (piComparison F fun _ : Fin 1 => M.carrier) ≫ F.map (M.funMap (f : LB.Functions 1))
    rw [CatStructure.map_piLift F (inv (piComparison F fun _ : Fin 1 => M.carrier))
      (fun _ : Fin 1 => M.funMap (f : LB.Functions 1)), IsIso.hom_inv_id_assoc]
  have hl : F.map (attrB M h f) ≫ F.map (sortSubB M f.target).arrow ≫
      (piComparison F fun _ : Fin 1 => M.carrier) = F.map (sortSubB M f.source).arrow ≫
        (piComparison F fun _ : Fin 1 => M.carrier) ≫
          Pi.lift fun _ : Fin 1 => (M.map F).funMap (f : LB.Functions 1) := by
    rw [← F.map_comp_assoc, attrB_arrow M h f, F.map_comp_assoc, key]
  refine (cancel_mono (F.map (sortSubB M f.target).arrow ≫
    piComparison F fun _ : Fin 1 => M.carrier)).1 ?_
  simp only [Category.assoc]
  rw [hl, mapSortIsoB_hom_comp_assoc, mapSortIsoB_hom_comp, attrB_arrow (M.map F) (h.map F) f]

/-- **Decoding commutes with inverse images**, for `𝕋_B`. -/
noncomputable def decodeB_map : decodeB (M.map F) (h.map F) ≅ mapB F (decodeB M h) :=
  isoMkB (mapSortIsoB F M .part) (mapSortIsoB F M .mat) (mapSortIsoB F M .str)
    (mapSortIsoB F M .re) (mapSortIsoB_attr F M h .pid) (mapSortIsoB_attr F M h .pname)
    (mapSortIsoB_attr F M h .manuf) (mapSortIsoB_attr F M h .mass)
    (mapSortIsoB_attr F M h .partMat) (mapSortIsoB_attr F M h .desig)
    (mapSortIsoB_attr F M h .dens)

end B

end Sheaf

end PaviotBridges.Paviot2026.ClassifyingMorita
