/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import PaviotBridges.Paviot2026.ClassifyingNatural

/-!
# `𝕋_A` and `𝕋_B` are Morita equivalent

The translations between the one-sorted structures of `𝕋_A` and `𝕋_B` in every topos of
sheaves: decode a one-sorted model into a many-sorted one, pass between `𝕋_A` and `𝕋_B` by
flattening (an equivalence, `Paviot2026.Categorical.flatten_isEquivalence`), and encode back.
With the round trips (`Paviot2026.ClassifyingRoundTrip`), the invariance under isomorphism
(`Paviot2026.ClassifyingCongr`) and the naturality of decoding (`Paviot2026.ClassifyingNatural`),
they satisfy the hypotheses of `moritaEquivalent_TA_TB_of_translations`.

## Main results

* `encA_map`, `encB_map`: encoding commutes with the inverse image of a geometric morphism, since
  a left adjoint preserves coproducts;
* `transAB`, `transBA`: the translations, inverse to each other on models
  (`transAB_isInverse`, `transBA_isInverse`);
* `moritaEquivalent_TA_TB`: **`𝕋_A` and `𝕋_B` are Morita equivalent**;
  `exists_orderIso_quotients_TA_TB`: their quotients correspond.
-/

@[expose] public section

namespace PaviotBridges.Paviot2026.ClassifyingMorita

open CategoryTheory CategoryTheory.Limits LeanPool.ClassifyingTopoi
  PaviotBridges.Paviot2026.Classifying

attribute [local instance high] Sheaf.instHasColimitsOfShape

/-! ## Encoding commutes with inverse images -/

section EncMap

variable {C C' : Type} [SmallCategory C] [SmallCategory C'] {J : GrothendieckTopology C}
  {K : GrothendieckTopology C'} (F : Sheaf J Type ⥤ Sheaf K Type) [F.IsLeftAdjoint]

section A

variable (N : Categorical.PreModelA (Sheaf J Type))

/-- The image of the sort `s` is the sort `s` of the image. -/
def mapSortObjIsoA : (s : ASort) → (F.obj (sortObjA N s) ≅ sortObjA (N.map F) s)
  | .part => Iso.refl _
  | .str => Iso.refl _
  | .re => Iso.refl _

omit [F.IsLeftAdjoint] in
@[reassoc]
theorem mapSortObjIsoA_attr (f : AFunc 1) :
    (mapSortObjIsoA F N .part).inv ≫ F.map (attrHomA N f) ≫ (mapSortObjIsoA F N f.target).hom =
      attrHomA (N.map F) f := by
  cases f <;> exact (Category.id_comp _).trans (Category.comp_id _)

/-- The image of the coproduct of the sorts is the coproduct of the images of the sorts. -/
noncomputable def encMapIsoA : F.obj (∐ sortObjA N) ≅ ∐ sortObjA (N.map F) :=
  (asIso (sigmaComparison F (sortObjA N))).symm ≪≫ Sigma.mapIso (mapSortObjIsoA F N)

@[reassoc]
theorem map_ι_encMapIsoA_hom (s : ASort) :
    F.map (Sigma.ι (sortObjA N) s) ≫ (encMapIsoA F N).hom =
      (mapSortObjIsoA F N s).hom ≫ Sigma.ι (sortObjA (N.map F)) s := by
  simp [encMapIsoA]

@[reassoc]
theorem ι_encMapIsoA_inv (s : ASort) :
    Sigma.ι (sortObjA (N.map F)) s ≫ (encMapIsoA F N).inv =
      (mapSortObjIsoA F N s).inv ≫ F.map (Sigma.ι (sortObjA N) s) :=
  (Iso.comp_inv_eq _).2 (by rw [Category.assoc, map_ι_encMapIsoA_hom, Iso.inv_hom_id_assoc])

theorem encFunA_encMapIsoA (f : AFunc 1) :
    F.map (encFunA N f) ≫ (encMapIsoA F N).hom =
      (encMapIsoA F N).hom ≫ encFunA (N.map F) f := by
  rw [← cancel_epi (encMapIsoA F N).inv, Iso.inv_hom_id_assoc]
  refine Sigma.hom_ext _ _ fun s => ?_
  rw [ι_encMapIsoA_inv_assoc, ← F.map_comp_assoc]
  by_cases hs : s = .part
  · subst hs
    rw [ι_encFunA_part N f, F.map_comp_assoc, map_ι_encMapIsoA_hom, ι_encFunA_part (N.map F) f,
      mapSortObjIsoA_attr_assoc]
  · rw [ι_encFunA_of_ne N f hs, map_ι_encMapIsoA_hom, Iso.inv_hom_id_assoc,
      ι_encFunA_of_ne (N.map F) f hs]

theorem map_ι_toPowOne_encMapIsoA (s : ASort) :
    F.map (Sigma.ι (sortObjA N) s ≫ toPowOne _) ≫
        (piComparison F fun _ : Fin 1 => ∐ sortObjA N) ≫
          Limits.Pi.map (fun _ => (encMapIsoA F N).hom) =
      (mapSortObjIsoA F N s).hom ≫ Sigma.ι (sortObjA (N.map F)) s ≫ toPowOne _ := by
  refine pow_one_ext ?_
  simp only [Category.assoc, Limits.Pi.map_π, piComparison_comp_π_assoc]
  rw [← F.map_comp_assoc]
  simp only [Category.assoc, toPowOne_comp_π, Category.comp_id, map_ι_encMapIsoA_hom]

variable [PreservesFiniteLimits F]

theorem encMapIsoA_funMap (f : AFunc 1) :
    ((encA N).map F).funMap (f : LA.Functions 1) ≫ (encMapIsoA F N).hom =
      Limits.Pi.map (fun _ => (encMapIsoA F N).hom) ≫
        (encA (N.map F)).funMap (f : LA.Functions 1) := by
  change inv (piComparison F fun _ : Fin 1 => ∐ sortObjA N) ≫
    F.map ((encA N).funMap (f : LA.Functions 1)) ≫ (encMapIsoA F N).hom = _
  rw [encA_funMap, encA_funMap, F.map_comp_assoc, inv_piComparison_comp_map_π_assoc,
    Limits.Pi.map_π_assoc, encFunA_encMapIsoA]

theorem encMapIsoA_sort (s : ASort) :
    sortSubA ((encA N).map F) s ≤ (Subobject.pullback
        (Limits.Pi.map fun _ : Fin 1 => (encMapIsoA F N).hom)).obj
          (sortSubA (encA (N.map F)) s) ∧
      sortSubA (encA (N.map F)) s ≤ (Subobject.pullback
        (Limits.Pi.map fun _ : Fin 1 => (encMapIsoA F N).inv)).obj (sortSubA ((encA N).map F) s) :=
  le_pullback_piMap_of_iso (encMapIsoA F N)
    (mapSortIsoA F (encA N) s ≪≫ F.mapIso (encSortIsoA N s) ≪≫ mapSortObjIsoA F N s ≪≫
      (encSortIsoA (N.map F) s).symm) (by
    rw [← mapSortIsoA_hom_comp F (encA N) s, ← encSortIsoA_hom_comp (N.map F) s]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [← encSortIsoA_hom_comp N s, F.map_comp_assoc, map_ι_toPowOne_encMapIsoA])

/-- **Encoding commutes with inverse images**, for `𝕋_A`. -/
theorem encA_map : ((encA N).map F).Isomorphic (encA (N.map F)) := by
  refine ⟨encMapIsoA F N, ⟨fun f => ?_, fun R => ?_⟩, ⟨fun f => ?_, fun R => ?_⟩⟩
  · cases f <;> exact encMapIsoA_funMap F N _
  · cases R with | is s => exact (encMapIsoA_sort F N s).1
  · cases f <;> exact funMap_inv_of_hom _ (encMapIsoA_funMap F N _)
  · cases R with | is s => exact (encMapIsoA_sort F N s).2

end A

section B

variable (N : Categorical.PreModelB (Sheaf J Type))

/-- The image of the sort `s` is the sort `s` of the image. -/
def mapSortObjIsoB : (s : BSort) → (F.obj (sortObjB N s) ≅ sortObjB (N.map F) s)
  | .part => Iso.refl _
  | .mat => Iso.refl _
  | .str => Iso.refl _
  | .re => Iso.refl _

omit [F.IsLeftAdjoint] in
@[reassoc]
theorem mapSortObjIsoB_attr (f : BFunc 1) :
    (mapSortObjIsoB F N f.source).inv ≫ F.map (attrHomB N f) ≫
        (mapSortObjIsoB F N f.target).hom = attrHomB (N.map F) f := by
  cases f <;> exact (Category.id_comp _).trans (Category.comp_id _)

/-- The image of the coproduct of the sorts is the coproduct of the images of the sorts. -/
noncomputable def encMapIsoB : F.obj (∐ sortObjB N) ≅ ∐ sortObjB (N.map F) :=
  (asIso (sigmaComparison F (sortObjB N))).symm ≪≫ Sigma.mapIso (mapSortObjIsoB F N)

@[reassoc]
theorem map_ι_encMapIsoB_hom (s : BSort) :
    F.map (Sigma.ι (sortObjB N) s) ≫ (encMapIsoB F N).hom =
      (mapSortObjIsoB F N s).hom ≫ Sigma.ι (sortObjB (N.map F)) s := by
  simp [encMapIsoB]

@[reassoc]
theorem ι_encMapIsoB_inv (s : BSort) :
    Sigma.ι (sortObjB (N.map F)) s ≫ (encMapIsoB F N).inv =
      (mapSortObjIsoB F N s).inv ≫ F.map (Sigma.ι (sortObjB N) s) :=
  (Iso.comp_inv_eq _).2 (by rw [Category.assoc, map_ι_encMapIsoB_hom, Iso.inv_hom_id_assoc])

theorem encFunB_encMapIsoB (f : BFunc 1) :
    F.map (encFunB N f) ≫ (encMapIsoB F N).hom =
      (encMapIsoB F N).hom ≫ encFunB (N.map F) f := by
  rw [← cancel_epi (encMapIsoB F N).inv, Iso.inv_hom_id_assoc]
  refine Sigma.hom_ext _ _ fun s => ?_
  rw [ι_encMapIsoB_inv_assoc, ← F.map_comp_assoc]
  by_cases hs : s = f.source
  · subst hs
    rw [ι_encFunB_source N f, F.map_comp_assoc, map_ι_encMapIsoB_hom,
      ι_encFunB_source (N.map F) f, mapSortObjIsoB_attr_assoc]
  · rw [ι_encFunB_of_ne N f hs, map_ι_encMapIsoB_hom, Iso.inv_hom_id_assoc,
      ι_encFunB_of_ne (N.map F) f hs]

theorem map_ι_toPowOne_encMapIsoB (s : BSort) :
    F.map (Sigma.ι (sortObjB N) s ≫ toPowOne _) ≫
        (piComparison F fun _ : Fin 1 => ∐ sortObjB N) ≫
          Limits.Pi.map (fun _ => (encMapIsoB F N).hom) =
      (mapSortObjIsoB F N s).hom ≫ Sigma.ι (sortObjB (N.map F)) s ≫ toPowOne _ := by
  refine pow_one_ext ?_
  simp only [Category.assoc, Limits.Pi.map_π, piComparison_comp_π_assoc]
  rw [← F.map_comp_assoc]
  simp only [Category.assoc, toPowOne_comp_π, Category.comp_id, map_ι_encMapIsoB_hom]

variable [PreservesFiniteLimits F]

theorem encMapIsoB_funMap (f : BFunc 1) :
    ((encB N).map F).funMap (f : LB.Functions 1) ≫ (encMapIsoB F N).hom =
      Limits.Pi.map (fun _ => (encMapIsoB F N).hom) ≫
        (encB (N.map F)).funMap (f : LB.Functions 1) := by
  change inv (piComparison F fun _ : Fin 1 => ∐ sortObjB N) ≫
    F.map ((encB N).funMap (f : LB.Functions 1)) ≫ (encMapIsoB F N).hom = _
  rw [encB_funMap, encB_funMap, F.map_comp_assoc, inv_piComparison_comp_map_π_assoc,
    Limits.Pi.map_π_assoc, encFunB_encMapIsoB]

theorem encMapIsoB_sort (s : BSort) :
    sortSubB ((encB N).map F) s ≤ (Subobject.pullback
        (Limits.Pi.map fun _ : Fin 1 => (encMapIsoB F N).hom)).obj
          (sortSubB (encB (N.map F)) s) ∧
      sortSubB (encB (N.map F)) s ≤ (Subobject.pullback
        (Limits.Pi.map fun _ : Fin 1 => (encMapIsoB F N).inv)).obj (sortSubB ((encB N).map F) s) :=
  le_pullback_piMap_of_iso (encMapIsoB F N)
    (mapSortIsoB F (encB N) s ≪≫ F.mapIso (encSortIsoB N s) ≪≫ mapSortObjIsoB F N s ≪≫
      (encSortIsoB (N.map F) s).symm) (by
    rw [← mapSortIsoB_hom_comp F (encB N) s, ← encSortIsoB_hom_comp (N.map F) s]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [← encSortIsoB_hom_comp N s, F.map_comp_assoc, map_ι_toPowOne_encMapIsoB])

/-- **Encoding commutes with inverse images**, for `𝕋_B`. -/
theorem encB_map : ((encB N).map F).Isomorphic (encB (N.map F)) := by
  refine ⟨encMapIsoB F N, ⟨fun f => ?_, fun R => ?_⟩, ⟨fun f => ?_, fun R => ?_⟩⟩
  · cases f <;> exact encMapIsoB_funMap F N _
  · cases R with | is s => exact (encMapIsoB_sort F N s).1
  · cases f <;> exact funMap_inv_of_hom _ (encMapIsoB_funMap F N _)
  · cases R with | is s => exact (encMapIsoB_sort F N s).2

end B

end EncMap

/-! ## Passing between `𝕋_A` and `𝕋_B` -/

section Lift

variable {E : Type*} [Category E] [Categorical.HasEffectiveEpiMonoFactorisations E]

/-- The many-sorted model of `𝕋_B` whose flattening is a given model of `𝕋_A`. -/
noncomputable abbrev liftB (X : Categorical.ModelA E) : Categorical.ModelB E :=
  Categorical.flatten.objPreimage X

/-- The flattening of `liftB X` is `X`. -/
noncomputable def liftB_flatten (X : Categorical.ModelA E) :
    (liftB X).toPreModelB.flatten ≅ X.toPreModelA :=
  isoOfModelA (Categorical.flatten.objObjPreimageIso X)

/-- `liftB` respects isomorphisms. -/
noncomputable def liftBIso {X : Categorical.ModelA E} {Y : Categorical.ModelB E}
    (e : Y.toPreModelB.flatten ≅ X.toPreModelA) : Y.toPreModelB ≅ (liftB X).toPreModelB :=
  isoOfModelB (Categorical.flatten.preimageIso
    (modelAIsoOf (Y := X) e ≪≫ (Categorical.flatten.objObjPreimageIso X).symm))

end Lift

/-! ## The translations -/

section Translations

variable {D : Type} [SmallCategory D] (K : GrothendieckTopology D)

/-- A structure of `𝕋_B` with every sort `X` and every attribute the identity. -/
def trivialB {E : Type*} [Category E] (X : E) : Categorical.PreModelB E where
  Part := X
  Mat := X
  Str := X
  Re := X
  pid := 𝟙 X
  pname := 𝟙 X
  manuf := 𝟙 X
  mass := 𝟙 X
  partMat := 𝟙 X
  desig := 𝟙 X
  dens := 𝟙 X

/-- A structure of `𝕋_A` with every sort `X` and every attribute the identity. -/
def trivialA {E : Type*} [Category E] (X : E) : Categorical.PreModelA E where
  Part := X
  Str := X
  Re := X
  pid := 𝟙 X
  pname := 𝟙 X
  matDesig := 𝟙 X
  manuf := 𝟙 X
  matDensity := 𝟙 X
  mass := 𝟙 X

theorem isModel_encB_modelB (Y : Categorical.ModelB (Sheaf K Type)) :
    (encB Y.toPreModelB).IsModel TB := by
  have := Y.desig_mono
  have := Y.partMat_effectiveEpi
  have : StrongEpi Y.toPreModelB.partMat := strongEpi_of_epi _
  exact isModel_encB _

/-- Decoding the encoding of a many-sorted model of `𝕋_B`. -/
noncomputable def decodeB_encB_modelB (Y : Categorical.ModelB (Sheaf K Type))
    (h : (encB Y.toPreModelB).IsModel TB) : decodeB (encB Y.toPreModelB) h ≅ Y.toPreModelB := by
  haveI := Y.desig_mono
  haveI := Y.partMat_effectiveEpi
  haveI : StrongEpi Y.toPreModelB.partMat := strongEpi_of_epi _
  exact decodeB_encB _

open Classical in
/-- The translation from `𝕋_A` to `𝕋_B`: decode, lift along flattening, encode. -/
noncomputable def trAB (M : CatStructure LA (Sheaf K Type)) : CatStructure LB (Sheaf K Type) :=
  if h : M.IsModel TA then encB (liftB (decodeModelA M h)).toPreModelB
  else encB (trivialB M.carrier)

theorem trAB_of_isModel {M : CatStructure LA (Sheaf K Type)} (h : M.IsModel TA) :
    trAB K M = encB (liftB (decodeModelA M h)).toPreModelB := by
  simp [trAB, h]

open Classical in
/-- The translation from `𝕋_B` to `𝕋_A`: decode, flatten, encode. -/
noncomputable def trBA (P : CatStructure LB (Sheaf K Type)) : CatStructure LA (Sheaf K Type) :=
  if h : P.IsModel TB then encA (Categorical.flatten.obj (decodeModelB P h)).toPreModelA
  else encA (trivialA P.carrier)

theorem trBA_of_isModel {P : CatStructure LB (Sheaf K Type)} (h : P.IsModel TB) :
    trBA K P = encA (Categorical.flatten.obj (decodeModelB P h)).toPreModelA := by
  simp [trBA, h]

end Translations

/-- **The translation from `𝕋_A` to `𝕋_B`**, natural in the topos. -/
noncomputable def transAB : SheafTranslation TA TB where
  tr K M := trAB K M
  isModel K M h := by
    rw [trAB_of_isModel K h]
    exact isModel_encB_modelB K _
  congr K M N hM hMN := by
    have hN := hMN.isModel hM
    rw [trAB_of_isModel K hM, trAB_of_isModel K hN]
    obtain ⟨e⟩ := decodeA_congr (isModel_TAPre hM) (isModel_TAPre hN) hMN
    exact encB_congr
      (liftBIso (X := decodeModelA N hN) (liftB_flatten (decodeModelA M hM) ≪≫ e))
  map K K' F _ _ M hM := by
    have hMF : (M.map F).IsModel TA := hM.map F
    rw [trAB_of_isModel K hM, trAB_of_isModel K' hMF]
    refine (encB_map F _).trans (encB_congr ?_)
    exact liftBIso (Y := (liftB (decodeModelA M hM)).map F)
      (Categorical.PreModelB.flattenMapIso F (liftB (decodeModelA M hM)).toPreModelB ≪≫
        (Categorical.PreModelA.mapFunctor F).mapIso (liftB_flatten (decodeModelA M hM)) ≪≫
        (decodeA_map F M (isModel_TAPre hM)).symm)

/-- **The translation from `𝕋_B` to `𝕋_A`**, natural in the topos. -/
noncomputable def transBA : SheafTranslation TB TA where
  tr K P := trBA K P
  isModel K P h := by
    rw [trBA_of_isModel K h]
    exact isModel_encA _ (Categorical.flatten.obj (decodeModelB P h)).fd
  congr K P Q hP hPQ := by
    have hQ := hPQ.isModel hP
    rw [trBA_of_isModel K hP, trBA_of_isModel K hQ]
    obtain ⟨e⟩ := decodeB_congr hP hQ hPQ
    exact encA_congr (flattenIso e)
  map K K' F _ _ P hP := by
    have hPF : (P.map F).IsModel TB := hP.map F
    rw [trBA_of_isModel K hP, trBA_of_isModel K' hPF]
    exact (encA_map F _).trans
      (encA_congr ((Categorical.PreModelB.flattenMapIso F _).symm ≪≫
        flattenIso (decodeB_map F P hP).symm))

/-- Going from `𝕋_A` to `𝕋_B` and back gives the model back. -/
theorem transAB_isInverse : transAB.IsInverse transBA := by
  intro D _ K M hM
  have key : ∀ (P : CatStructure LB (Sheaf K Type)) (hP : P.IsModel TB),
      P = encB (liftB (decodeModelA M hM)).toPreModelB → (trBA K P).Isomorphic M := by
    rintro P hP rfl
    rw [trBA_of_isModel K hP]
    exact (encA_congr (flattenIso (decodeB_encB_modelB K _ hP) ≪≫
      liftB_flatten (decodeModelA M hM))).trans
      (encA_decodeA_isomorphic M (isModel_TAPre hM))
  exact key _ (transAB.isModel K M hM) (trAB_of_isModel K hM)

/-- Going from `𝕋_B` to `𝕋_A` and back gives the model back. -/
theorem transBA_isInverse : transBA.IsInverse transAB := by
  intro D _ K P hP
  have key : ∀ (Q : CatStructure LA (Sheaf K Type)) (hQ : Q.IsModel TA),
      Q = encA (Categorical.flatten.obj (decodeModelB P hP)).toPreModelA →
        (trAB K Q).Isomorphic P := by
    rintro Q hQ rfl
    rw [trAB_of_isModel K hQ]
    refine (encB_congr ?_).trans (encB_decodeB_isomorphic P hP)
    exact (liftBIso (X := decodeModelA _ hQ) (Y := decodeModelB P hP)
      (decodeA_encA _).symm).symm
  exact key _ (transBA.isModel K P hP) (trBA_of_isModel K hP)

/-- **`𝕋_A` and `𝕋_B` are Morita equivalent**: their classifying topoi are equivalent. -/
theorem moritaEquivalent_TA_TB : MoritaEquivalent TA TB :=
  moritaEquivalent_TA_TB_of_translations transAB transBA transAB_isInverse transBA_isInverse

/-- **The quotients of `𝕋_A` and `𝕋_B` correspond**, through the Morita equivalence, Morita
equivalent quotient to Morita equivalent quotient. -/
theorem exists_orderIso_quotients_TA_TB :
    ∃ Ψ : TA.Quotients ≃o TB.Quotients, ∀ (T₁ : TA.QuotientTheory) (T₂ : TB.QuotientTheory),
      Ψ (toAntisymmetrization _ T₁) = toAntisymmetrization _ T₂ →
        MoritaEquivalent T₁.val T₂.val :=
  exists_orderIso_quotients_of_moritaEquivalent moritaEquivalent_TA_TB

end PaviotBridges.Paviot2026.ClassifyingMorita
