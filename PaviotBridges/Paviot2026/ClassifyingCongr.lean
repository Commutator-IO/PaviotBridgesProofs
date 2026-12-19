/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import PaviotBridges.Paviot2026.ClassifyingRoundTrip

/-!
# The encodings and decodings respect isomorphisms

Isomorphic many-sorted structures have isomorphic one-sorted encodings (`encA_congr`,
`encB_congr`), and isomorphic one-sorted models have isomorphic many-sorted decodings
(`decodeA_congr`, `decodeB_congr`): an isomorphism of one-sorted structures maps each sort onto
the same sort, so it restricts to isomorphisms of the sorts commuting with the attributes.
-/

@[expose] public section

namespace PaviotBridges.Paviot2026.ClassifyingMorita

open CategoryTheory CategoryTheory.Limits LeanPool.ClassifyingTopoi
  PaviotBridges.Paviot2026.Classifying

universe v u

/-! ## Generalities -/

section Generic

variable {E : Type u} [Category.{v} E]

/-- An isomorphism of structures restricts to an isomorphism between the interpretations of a
unary relation. -/
theorem exists_iso_of_isHom [HasFiniteLimits E] [HasImages E] {L : FirstOrder.Language}
    {M M' : CatStructure L E} {e : M.carrier ≅ M'.carrier} (hhom : M.IsHom M' e.hom)
    (hinv : M'.IsHom M e.inv) (R : L.Relations 1) :
    ∃ a : (imageSubobject (M.relMap R).hom : E) ≅ (imageSubobject (M'.relMap R).hom : E),
      (imageSubobject (M.relMap R).hom).arrow ≫ Limits.Pi.map (fun _ => e.hom) =
        a.hom ≫ (imageSubobject (M'.relMap R).hom).arrow := by
  obtain ⟨a, ha⟩ := exists_comp_of_le_pullback (hhom.relMap R)
  obtain ⟨b, hb⟩ := exists_comp_of_le_pullback (hinv.relMap R)
  have hm : Limits.Pi.map (fun _ : Fin 1 => e.hom) ≫ Limits.Pi.map (fun _ => e.inv) =
      𝟙 _ := by
    ext
    simp
  have hm' : Limits.Pi.map (fun _ : Fin 1 => e.inv) ≫ Limits.Pi.map (fun _ => e.hom) = 𝟙 _ := by
    ext
    simp
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine (cancel_mono (imageSubobject (M.relMap R).hom).arrow).1 ?_
    rw [Category.assoc, ← hb, ← Category.assoc, ← ha, Category.assoc, hm, Category.comp_id,
      Category.id_comp]
  · refine (cancel_mono (imageSubobject (M'.relMap R).hom).arrow).1 ?_
    rw [Category.assoc, ← ha, ← Category.assoc, ← hb, Category.assoc, hm', Category.comp_id,
      Category.id_comp]

/-- Flattening respects isomorphisms. -/
def flattenIso {N N' : Categorical.PreModelB E} (e : N ≅ N') : N.flatten ≅ N'.flatten where
  hom := Categorical.PreModelB.Hom.flatten e.hom
  inv := Categorical.PreModelB.Hom.flatten e.inv
  hom_inv_id := Categorical.PreModelA.Hom.ext
    (congrArg Categorical.PreModelB.Hom.part e.hom_inv_id)
    (congrArg Categorical.PreModelB.Hom.str e.hom_inv_id)
    (congrArg Categorical.PreModelB.Hom.re e.hom_inv_id)
  inv_hom_id := Categorical.PreModelA.Hom.ext
    (congrArg Categorical.PreModelB.Hom.part e.inv_hom_id)
    (congrArg Categorical.PreModelB.Hom.str e.inv_hom_id)
    (congrArg Categorical.PreModelB.Hom.re e.inv_hom_id)

/-- An isomorphism of models of `𝕋_A` is an isomorphism of structures. -/
def isoOfModelA {X Y : Categorical.ModelA E} (e : X ≅ Y) : X.toPreModelA ≅ Y.toPreModelA :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

/-- An isomorphism of structures of models of `𝕋_A` is an isomorphism of models. -/
def modelAIsoOf {X Y : Categorical.ModelA E} (e : X.toPreModelA ≅ Y.toPreModelA) : X ≅ Y :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

/-- An isomorphism of models of `𝕋_B` is an isomorphism of structures. -/
def isoOfModelB {X Y : Categorical.ModelB E} (e : X ≅ Y) : X.toPreModelB ≅ Y.toPreModelB :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

end Generic

/-! ## The encodings respect isomorphisms -/

section EncCongrA

variable {E : Type u} [Category.{v} E] [HasCoproducts.{0} E] {N N' : Categorical.PreModelA E}
  (e : N ≅ N')

/-- The isomorphisms of the sorts. -/
def sortIsoA : (s : ASort) → (sortObjA N s ≅ sortObjA N' s)
  | .part => ⟨Categorical.PreModelA.Hom.part e.hom, Categorical.PreModelA.Hom.part e.inv,
      congrArg Categorical.PreModelA.Hom.part e.hom_inv_id,
      congrArg Categorical.PreModelA.Hom.part e.inv_hom_id⟩
  | .str => ⟨Categorical.PreModelA.Hom.str e.hom, Categorical.PreModelA.Hom.str e.inv,
      congrArg Categorical.PreModelA.Hom.str e.hom_inv_id,
      congrArg Categorical.PreModelA.Hom.str e.inv_hom_id⟩
  | .re => ⟨Categorical.PreModelA.Hom.re e.hom, Categorical.PreModelA.Hom.re e.inv,
      congrArg Categorical.PreModelA.Hom.re e.hom_inv_id,
      congrArg Categorical.PreModelA.Hom.re e.inv_hom_id⟩

omit [HasCoproducts.{0} E] in
@[reassoc]
theorem attrHomA_sortIsoA (f : AFunc 1) :
    attrHomA N f ≫ (sortIsoA e f.target).hom = (sortIsoA e .part).hom ≫ attrHomA N' f := by
  cases f
  · exact (Categorical.PreModelA.Hom.pid e.hom).symm
  · exact (Categorical.PreModelA.Hom.pname e.hom).symm
  · exact (Categorical.PreModelA.Hom.matDesig e.hom).symm
  · exact (Categorical.PreModelA.Hom.manuf e.hom).symm
  · exact (Categorical.PreModelA.Hom.matDensity e.hom).symm
  · exact (Categorical.PreModelA.Hom.mass e.hom).symm

variable [HasFiniteLimits E]

/-- The isomorphism of the carriers of the encodings. -/
noncomputable def encCarrierIsoA : (encA N).carrier ≅ (encA N').carrier :=
  Sigma.mapIso (sortIsoA e)

@[reassoc]
theorem ι_encCarrierIsoA_hom (s : ASort) :
    Sigma.ι (sortObjA N) s ≫ (encCarrierIsoA e).hom =
      (sortIsoA e s).hom ≫ Sigma.ι (sortObjA N') s := by
  simp [encCarrierIsoA]

theorem encFunA_encCarrierIsoA (f : AFunc 1) :
    encFunA N f ≫ (encCarrierIsoA e).hom = (encCarrierIsoA e).hom ≫ encFunA N' f := by
  refine Sigma.hom_ext _ _ fun s => ?_
  rw [ι_encCarrierIsoA_hom_assoc]
  by_cases hs : s = .part
  · subst hs
    rw [ι_encFunA_part_assoc, ι_encCarrierIsoA_hom, ι_encFunA_part, attrHomA_sortIsoA_assoc]
  · rw [ι_encFunA_of_ne_assoc N f hs, ι_encCarrierIsoA_hom, ι_encFunA_of_ne N' f hs]

theorem encCarrierIsoA_funMap (f : AFunc 1) :
    (encA N).funMap (f : LA.Functions 1) ≫ (encCarrierIsoA e).hom =
      Limits.Pi.map (fun _ => (encCarrierIsoA e).hom) ≫
        (encA N').funMap (f : LA.Functions 1) := by
  rw [encA_funMap, encA_funMap]
  refine (cancel_epi (toPowOne _)).1 ?_
  simp only [Category.assoc, toPowOne_comp_π_assoc, toPowOne_comp_piMap_assoc]
  exact encFunA_encCarrierIsoA e f

variable [HasImages E] [FinitaryExtensive E]

theorem encCarrierIsoA_sort (s : ASort) :
    sortSubA (encA N) s ≤ (Subobject.pullback
        (Limits.Pi.map fun _ : Fin 1 => (encCarrierIsoA e).hom)).obj (sortSubA (encA N') s) ∧
      sortSubA (encA N') s ≤ (Subobject.pullback
        (Limits.Pi.map fun _ : Fin 1 => (encCarrierIsoA e).inv)).obj (sortSubA (encA N) s) :=
  le_pullback_piMap_of_iso (encCarrierIsoA e)
    (encSortIsoA N s ≪≫ sortIsoA e s ≪≫ (encSortIsoA N' s).symm)
    (by simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← encSortIsoA_hom_comp N s,
      ← encSortIsoA_hom_comp N' s, toPowOne_comp_piMap, ι_encCarrierIsoA_hom_assoc,
      Iso.inv_hom_id_assoc])

include e in
/-- **Isomorphic structures of `𝕋_A` have isomorphic encodings.** -/
theorem encA_congr : (encA N).Isomorphic (encA N') := by
  refine ⟨encCarrierIsoA e, ⟨fun f => ?_, fun R => ?_⟩, ⟨fun f => ?_, fun R => ?_⟩⟩
  · cases f <;> exact encCarrierIsoA_funMap e _
  · cases R with | is s => exact (encCarrierIsoA_sort e s).1
  · cases f <;> exact funMap_inv_of_hom _ (encCarrierIsoA_funMap e _)
  · cases R with | is s => exact (encCarrierIsoA_sort e s).2

end EncCongrA

section EncCongrB

variable {E : Type u} [Category.{v} E] [HasCoproducts.{0} E] {N N' : Categorical.PreModelB E}
  (e : N ≅ N')

/-- The isomorphisms of the sorts. -/
def sortIsoB : (s : BSort) → (sortObjB N s ≅ sortObjB N' s)
  | .part => ⟨Categorical.PreModelB.Hom.part e.hom, Categorical.PreModelB.Hom.part e.inv,
      congrArg Categorical.PreModelB.Hom.part e.hom_inv_id,
      congrArg Categorical.PreModelB.Hom.part e.inv_hom_id⟩
  | .mat => ⟨Categorical.PreModelB.Hom.mat e.hom, Categorical.PreModelB.Hom.mat e.inv,
      congrArg Categorical.PreModelB.Hom.mat e.hom_inv_id,
      congrArg Categorical.PreModelB.Hom.mat e.inv_hom_id⟩
  | .str => ⟨Categorical.PreModelB.Hom.str e.hom, Categorical.PreModelB.Hom.str e.inv,
      congrArg Categorical.PreModelB.Hom.str e.hom_inv_id,
      congrArg Categorical.PreModelB.Hom.str e.inv_hom_id⟩
  | .re => ⟨Categorical.PreModelB.Hom.re e.hom, Categorical.PreModelB.Hom.re e.inv,
      congrArg Categorical.PreModelB.Hom.re e.hom_inv_id,
      congrArg Categorical.PreModelB.Hom.re e.inv_hom_id⟩

omit [HasCoproducts.{0} E] in
@[reassoc]
theorem attrHomB_sortIsoB (f : BFunc 1) :
    attrHomB N f ≫ (sortIsoB e f.target).hom = (sortIsoB e f.source).hom ≫ attrHomB N' f := by
  cases f
  · exact (Categorical.PreModelB.Hom.pid e.hom).symm
  · exact (Categorical.PreModelB.Hom.pname e.hom).symm
  · exact (Categorical.PreModelB.Hom.manuf e.hom).symm
  · exact (Categorical.PreModelB.Hom.partMat e.hom).symm
  · exact (Categorical.PreModelB.Hom.mass e.hom).symm
  · exact (Categorical.PreModelB.Hom.desig e.hom).symm
  · exact (Categorical.PreModelB.Hom.dens e.hom).symm

variable [HasFiniteLimits E]

/-- The isomorphism of the carriers of the encodings. -/
noncomputable def encCarrierIsoB : (encB N).carrier ≅ (encB N').carrier :=
  Sigma.mapIso (sortIsoB e)

@[reassoc]
theorem ι_encCarrierIsoB_hom (s : BSort) :
    Sigma.ι (sortObjB N) s ≫ (encCarrierIsoB e).hom =
      (sortIsoB e s).hom ≫ Sigma.ι (sortObjB N') s := by
  simp [encCarrierIsoB]

theorem encFunB_encCarrierIsoB (f : BFunc 1) :
    encFunB N f ≫ (encCarrierIsoB e).hom = (encCarrierIsoB e).hom ≫ encFunB N' f := by
  refine Sigma.hom_ext _ _ fun s => ?_
  rw [ι_encCarrierIsoB_hom_assoc]
  by_cases hs : s = f.source
  · subst hs
    rw [ι_encFunB_source_assoc, ι_encCarrierIsoB_hom, ι_encFunB_source, attrHomB_sortIsoB_assoc]
  · rw [ι_encFunB_of_ne_assoc N f hs, ι_encCarrierIsoB_hom, ι_encFunB_of_ne N' f hs]

theorem encCarrierIsoB_funMap (f : BFunc 1) :
    (encB N).funMap (f : LB.Functions 1) ≫ (encCarrierIsoB e).hom =
      Limits.Pi.map (fun _ => (encCarrierIsoB e).hom) ≫
        (encB N').funMap (f : LB.Functions 1) := by
  rw [encB_funMap, encB_funMap]
  refine (cancel_epi (toPowOne _)).1 ?_
  simp only [Category.assoc, toPowOne_comp_π_assoc, toPowOne_comp_piMap_assoc]
  exact encFunB_encCarrierIsoB e f

variable [HasImages E] [FinitaryExtensive E]

theorem encCarrierIsoB_sort (s : BSort) :
    sortSubB (encB N) s ≤ (Subobject.pullback
        (Limits.Pi.map fun _ : Fin 1 => (encCarrierIsoB e).hom)).obj (sortSubB (encB N') s) ∧
      sortSubB (encB N') s ≤ (Subobject.pullback
        (Limits.Pi.map fun _ : Fin 1 => (encCarrierIsoB e).inv)).obj (sortSubB (encB N) s) :=
  le_pullback_piMap_of_iso (encCarrierIsoB e)
    (encSortIsoB N s ≪≫ sortIsoB e s ≪≫ (encSortIsoB N' s).symm)
    (by simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← encSortIsoB_hom_comp N s,
      ← encSortIsoB_hom_comp N' s, toPowOne_comp_piMap, ι_encCarrierIsoB_hom_assoc,
      Iso.inv_hom_id_assoc])

include e in
/-- **Isomorphic structures of `𝕋_B` have isomorphic encodings.** -/
theorem encB_congr : (encB N).Isomorphic (encB N') := by
  refine ⟨encCarrierIsoB e, ⟨fun f => ?_, fun R => ?_⟩, ⟨fun f => ?_, fun R => ?_⟩⟩
  · cases f <;> exact encCarrierIsoB_funMap e _
  · cases R with | is s => exact (encCarrierIsoB_sort e s).1
  · cases f <;> exact funMap_inv_of_hom _ (encCarrierIsoB_funMap e _)
  · cases R with | is s => exact (encCarrierIsoB_sort e s).2

end EncCongrB

/-! ## The decodings respect isomorphisms -/

section DecCongr

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] [HasImages E] [HasCoproducts.{0} E]

/-- **Isomorphic one-sorted models of `𝕋_{A'}` have isomorphic decodings.** -/
theorem decodeA_congr {M M' : CatStructure LA E} (h : M.IsModel TAPre) (h' : M'.IsModel TAPre)
    (hM : M.Isomorphic M') : Nonempty (decodeA M h ≅ decodeA M' h') := by
  obtain ⟨e, hhom, hinv⟩ := hM
  have hiso : ∀ s : ASort, ∃ a : (sortSubA M s : E) ≅ (sortSubA M' s : E),
      (sortSubA M s).arrow ≫ Limits.Pi.map (fun _ => e.hom) = a.hom ≫ (sortSubA M' s).arrow :=
    fun s => exists_iso_of_isHom hhom hinv (ARel.is s : LA.Relations 1)
  choose a ha using hiso
  have hattr : ∀ f : AFunc 1,
      (a .part).hom ≫ attrA M' h' f = attrA M h f ≫ (a f.target).hom := by
    intro f
    refine (cancel_mono (sortSubA M' f.target).arrow).1 (pow_one_ext ?_)
    simp only [Category.assoc]
    have hf : M.funMap (f : LA.Functions 1) ≫ e.hom =
        Limits.Pi.map (fun _ => e.hom) ≫ M'.funMap (f : LA.Functions 1) := hhom.funMap _
    rw [← arrow_funMap M' h' f, ← reassoc_of% (ha f.target), Limits.Pi.map_π,
      ← reassoc_of% (arrow_funMap M h f), hf, reassoc_of% (ha .part)]
  exact ⟨isoMkA (a .part) (a .str) (a .re) (hattr .pid) (hattr .pname) (hattr .matDesig)
    (hattr .manuf) (hattr .matDensity) (hattr .mass)⟩

/-- **Isomorphic one-sorted models of `𝕋_B` have isomorphic decodings.** -/
theorem decodeB_congr {M M' : CatStructure LB E} (h : M.IsModel TB) (h' : M'.IsModel TB)
    (hM : M.Isomorphic M') : Nonempty (decodeB M h ≅ decodeB M' h') := by
  obtain ⟨e, hhom, hinv⟩ := hM
  have hiso : ∀ s : BSort, ∃ a : (sortSubB M s : E) ≅ (sortSubB M' s : E),
      (sortSubB M s).arrow ≫ Limits.Pi.map (fun _ => e.hom) = a.hom ≫ (sortSubB M' s).arrow :=
    fun s => exists_iso_of_isHom hhom hinv (BRel.is s : LB.Relations 1)
  choose a ha using hiso
  have hattr : ∀ f : BFunc 1,
      (a f.source).hom ≫ attrB M' h' f = attrB M h f ≫ (a f.target).hom := by
    intro f
    refine (cancel_mono (sortSubB M' f.target).arrow).1 (pow_one_ext ?_)
    simp only [Category.assoc]
    have hf : M.funMap (f : LB.Functions 1) ≫ e.hom =
        Limits.Pi.map (fun _ => e.hom) ≫ M'.funMap (f : LB.Functions 1) := hhom.funMap _
    rw [← arrow_funMapB M' h' f, ← reassoc_of% (ha f.target), Limits.Pi.map_π,
      ← reassoc_of% (arrow_funMapB M h f), hf, reassoc_of% (ha f.source)]
  exact ⟨isoMkB (a .part) (a .mat) (a .str) (a .re) (hattr .pid) (hattr .pname) (hattr .manuf)
    (hattr .mass) (hattr .partMat) (hattr .desig) (hattr .dens)⟩

end DecCongr

end PaviotBridges.Paviot2026.ClassifyingMorita
