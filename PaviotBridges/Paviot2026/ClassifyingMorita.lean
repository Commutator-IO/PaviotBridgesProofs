/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import PaviotBridges.Paviot2026.ClassifyingManySorted

/-!
# Toward the Morita equivalence of `𝕋_A` and `𝕋_B`

Levels (b) and (c) of the plan in `Paviot2026.Classifying`: from the equivalence of many-sorted
models in every sheaf topos (`Classifying.nonempty_equivalence_sheaf`) to the Morita equivalence
`MoritaEquivalent TA TB` of lean-pool.

## Main definitions

* `SheafTranslation T T'`: a translation of the one-sorted structures of a language into those of
  another, in every topos of sheaves on a small site, sending models of `T` to models of `T'`,
  respecting isomorphisms of models and commuting, up to isomorphism, with inverse images of
  geometric morphisms; `SheafTranslation.IsInverse`: a round trip that returns every model of `T`
  up to isomorphism;
* `decodeA`, `decodeModelA`, `decodeB`, `decodeModelB`: the many-sorted structure of a one-sorted
  model, lean-pool's `ManySorted.decodeCat` read through `Paviot2026.ClassifyingManySorted`. The
  sorts are the subobjects cut out by the sort predicates, the attributes their restrictions.

## Main results

Level (c), the reduction:
* `nonempty_equivalence_of_translations`, `moritaEquivalent_of_translations`: two translations
  inverse to each other on models give an equivalence between the topoi of sheaves on any
  classifying sites of `T` and `T'`, hence a Morita equivalence. The proof follows lean-pool's
  `IsClassifyingSite.exists_equivalence`, the case of the identity translation;
* `moritaEquivalent_TA_TB_of_translations`: `MoritaEquivalent TA TB`, given such translations
  between `TA` and `TB`.

Level (b), decoding, through `ManySorted.isModel_decodeCat` and the many-sorted theories `msTA`,
`msTB`:
* `decodeA_fd`: the decoding of a one-sorted model of `TA` satisfies the FD, so it is a `ModelA`
  (`decodeModelA`); `exists_modelB_of_isModel_TA`: in a topos of sheaves it is the flattening of a
  `ModelB`;
* `decodeB_desig_mono` (axiom `inj`) and `decodeB_partMat_epi` (axiom `surj`, an existential read
  as an image): the decoding of a one-sorted model of `TB` is a `ModelB` in a topos of sheaves
  (`decodeModelB`), where every epimorphism is effective.

## Where the translations are built

The translations `SheafTranslation TA TB` and `SheafTranslation TB TA` are built downstream:
the encoding of a many-sorted model as a one-sorted structure (`Paviot2026.ClassifyingEncode`),
the round trips, the invariance under isomorphism and the naturality along inverse images
(`Paviot2026.ClassifyingRoundTrip`), all from lean-pool's `ManySorted.IsEncoding`, and the assembly
into `moritaEquivalent_TA_TB` (`Paviot2026.ClassifyingUnconditional`).
-/

@[expose] public section

namespace PaviotBridges.Paviot2026.ClassifyingMorita

open CategoryTheory CategoryTheory.Limits LeanPool.ClassifyingTopoi
  PaviotBridges.Paviot2026.Classifying

attribute [local instance high] Sheaf.instHasColimitsOfShape

universe u₁ u₂ u₃ u₄ u v

/-! ## Level (c): translations natural in the topos give a Morita equivalence -/

section Reduction

variable {L : FirstOrder.Language.{u₁, u₂}} {L' : FirstOrder.Language.{u₃, u₄}}

/-- A translation of the structures of `L` into those of `L'` in every topos of sheaves on a small
site: models of `T` go to models of `T'`, isomorphic models to isomorphic structures, and the
translation commutes, up to isomorphism, with the inverse image of every geometric morphism (a
left exact left adjoint between topoi of sheaves). -/
structure SheafTranslation (T : GeometricTheory.{u} L) (T' : GeometricTheory.{u} L') where
  /-- The translation of a structure. -/
  tr : ∀ {D : Type u} [SmallCategory D] (K : GrothendieckTopology D),
    CatStructure L (Sheaf K (Type u)) → CatStructure L' (Sheaf K (Type u))
  /-- Models of `T` go to models of `T'`. -/
  isModel : ∀ {D : Type u} [SmallCategory D] (K : GrothendieckTopology D)
    (M : CatStructure L (Sheaf K (Type u))), M.IsModel T → (tr K M).IsModel T'
  /-- Isomorphic models go to isomorphic structures. -/
  congr : ∀ {D : Type u} [SmallCategory D] (K : GrothendieckTopology D)
    (M N : CatStructure L (Sheaf K (Type u))), M.IsModel T → M.Isomorphic N →
      (tr K M).Isomorphic (tr K N)
  /-- The translation commutes with inverse images. -/
  map : ∀ {D D' : Type u} [SmallCategory D] [SmallCategory D'] (K : GrothendieckTopology D)
    (K' : GrothendieckTopology D') (F : Sheaf K (Type u) ⥤ Sheaf K' (Type u))
    [PreservesFiniteLimits F] [F.IsLeftAdjoint] (M : CatStructure L (Sheaf K (Type u))),
    M.IsModel T → ((tr K M).map F).Isomorphic (tr K' (M.map F))

variable {T : GeometricTheory.{u} L} {T' : GeometricTheory.{u} L'}

/-- `t'` undoes `t` on models of `T`, up to isomorphism. -/
def SheafTranslation.IsInverse (t : SheafTranslation T T') (t' : SheafTranslation T' T) : Prop :=
  ∀ {D : Type u} [SmallCategory D] (K : GrothendieckTopology D)
    (M : CatStructure L (Sheaf K (Type u))), M.IsModel T → (t'.tr K (t.tr K M)).Isomorphic M

/-- **Level (c).** Translations between `T` and `T'`, natural in the topos and inverse to each
other on models, give an equivalence between the topoi of sheaves on any classifying sites. -/
theorem nonempty_equivalence_of_translations (t : SheafTranslation T T')
    (t' : SheafTranslation T' T) (ht : t.IsInverse t') (ht' : t'.IsInverse t) {C D : Type u}
    [SmallCategory C] [SmallCategory D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {U : CatStructure L (Sheaf J (Type u))} {V : CatStructure L' (Sheaf K (Type u))}
    (hU : IsClassifyingSite T J U) (hV : IsClassifyingSite T' K V) :
    Nonempty (Sheaf J (Type u) ≌ Sheaf K (Type u)) := by
  obtain ⟨F, _, hF, hUF⟩ := hV.exists_isomorphic (t.isModel J U hU.isModel)
  obtain ⟨G, _, hG, hVG⟩ := hU.exists_isomorphic (t'.isModel K V hV.isModel)
  have hGF : (U.map (G ⋙ F)).Isomorphic (U.map (𝟭 _)) :=
    (U.isomorphic_map_comp G F).trans <| (hVG.symm.map F).trans <|
      (t'.map K J F V hV.isModel).trans <|
        (t'.congr J _ _ (hV.isModel.map F) hUF.symm).trans <|
          (ht J U hU.isModel).trans U.isomorphic_map_id.symm
  have hFG : (V.map (F ⋙ G)).Isomorphic (V.map (𝟭 _)) :=
    (V.isomorphic_map_comp F G).trans <| (hUF.symm.map G).trans <|
      (t.map J K G U hU.isModel).trans <|
        (t.congr K _ _ (hU.isModel.map G) hVG.symm).trans <|
          (ht' K V hV.isModel).trans V.isomorphic_map_id.symm
  obtain ⟨η⟩ := hU.nonempty_iso (G ⋙ F) (𝟭 _) inferInstance inferInstance hGF
  obtain ⟨ε⟩ := hV.nonempty_iso (F ⋙ G) (𝟭 _) inferInstance inferInstance hFG
  exact ⟨CategoryTheory.Equivalence.mk G F η.symm ε⟩

/-- **Level (c).** Translations between `T` and `T'`, natural in the topos and inverse to each
other on models, make `T` and `T'` Morita equivalent, as soon as both have classifying sites. -/
theorem moritaEquivalent_of_translations (t : SheafTranslation T T')
    (t' : SheafTranslation T' T) (ht : t.IsInverse t') (ht' : t'.IsInverse t) {C D : Type u}
    [SmallCategory C] [SmallCategory D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {U : CatStructure L (Sheaf J (Type u))} {V : CatStructure L' (Sheaf K (Type u))}
    (hU : IsClassifyingSite T J U) (hV : IsClassifyingSite T' K V) : MoritaEquivalent T T' :=
  (hU.moritaEquivalent_iff hV).2 (nonempty_equivalence_of_translations t t' ht ht' hU hV)

end Reduction

/-! ## Level (b): the many-sorted model of a one-sorted model, in a category -/

section Decode

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] [HasImages E] [HasCoproducts.{0} E]

/-- **Level (b), decoding.** The many-sorted structure of a one-sorted model of `𝕋_{A'}` in a
category: lean-pool's `ManySorted.decodeCat`. The sorts are the subobjects cut out by the sort
predicates, the attributes their restrictions. -/
noncomputable def decodeA (M : CatStructure LA E) (h : M.IsModel TAPre) : Categorical.PreModelA E :=
  ofMCatA.obj (ManySorted.decodeCat ((isModel_typing_iff_TAPre M).2 h))

/-- A model of `𝕋_A` is a model of `𝕋_{A'}`. -/
theorem isModel_TAPre {M : CatStructure LA E} (h : M.IsModel TA) : M.IsModel TAPre :=
  fun σ hσ => h σ (TAPre_subset_TA hσ)

/-- A model of `𝕋_B` is a model of lean-pool's typing theory of `SB`. -/
theorem isModel_typingB {M : CatStructure LB E} (h : M.IsModel TB) :
    (M.reduct lhomB').IsModel SB.typing :=
  fun σ hσ => (isModel_enc_iff_TB M).2 h σ (.inl hσ)

/-- **Level (b), decoding.** The many-sorted structure of a one-sorted model of `𝕋_B` in a
category (lean-pool, `ManySorted.decodeCat`). -/
noncomputable def decodeB (M : CatStructure LB E) (h : M.IsModel TB) : Categorical.PreModelB E :=
  ofMCatB.obj (ManySorted.decodeCat (isModel_typingB h))

variable [FinitaryExtensive E]

/-- **Level (b), decoding.** The many-sorted structure of a one-sorted model of `𝕋_A` satisfies
the FD: it is a model of the many-sorted theory `msTA`. -/
theorem decodeA_fd (M : CatStructure LA E) (h : M.IsModel TA) :
    (decodeA M (isModel_TAPre h)).FD :=
  (isModel_msTA_iff _).1 (ManySorted.isModel_decodeCat ((isModel_enc_iff_TA M).2 h))

/-- **Level (b), decoding.** A one-sorted model of `𝕋_A` in a category gives a many-sorted model
of `𝕋_A` in the sense of `Paviot2026.Categorical`. -/
noncomputable def decodeModelA (M : CatStructure LA E) (h : M.IsModel TA) :
    Categorical.ModelA E where
  toPreModelA := decodeA M (isModel_TAPre h)
  fd := decodeA_fd M h

/-- The many-sorted structure of a one-sorted model of `𝕋_B` is a model of `msTB`. -/
theorem isModel_msTB_decodeCat {M : CatStructure LB E} (h : M.IsModel TB) :
    (ManySorted.decodeCat (isModel_typingB h)).IsModel msTB :=
  ManySorted.isModel_decodeCat ((isModel_enc_iff_TB M).2 h)

/-- **Level (b), decoding.** In the many-sorted structure of a one-sorted model of `𝕋_B`,
`designation` is a monomorphism (axiom `inj`). -/
theorem decodeB_desig_mono (M : CatStructure LB E) (h : M.IsModel TB) : Mono (decodeB M h).desig :=
  mono_desig_of_isModel_msTB (isModel_msTB_decodeCat h)

/-- **Level (b), decoding.** In the many-sorted structure of a one-sorted model of `𝕋_B`,
`part_mat` is an epimorphism (axiom `surj`, an existential read as an image). -/
theorem decodeB_partMat_epi (M : CatStructure LB E) (h : M.IsModel TB) :
    Epi (decodeB M h).partMat :=
  epi_partMat_of_isModel_msTB (isModel_msTB_decodeCat h)

end Decode

/-- **Level (b), decoding.** A one-sorted model of `𝕋_B` in a topos of sheaves gives a
many-sorted model of `𝕋_B` in the sense of `Paviot2026.Categorical`: there every epimorphism is
regular, hence effective. -/
noncomputable def decodeModelB {C : Type} [SmallCategory C] {J : GrothendieckTopology C}
    (M : CatStructure LB (Sheaf J Type)) (h : M.IsModel TB) :
    Categorical.ModelB (Sheaf J Type) where
  toPreModelB := decodeB M h
  desig_mono := decodeB_desig_mono M h
  partMat_effectiveEpi := by
    have := decodeB_partMat_epi M h
    have : IsRegularEpi (decodeB M h).partMat := IsRegularEpiCategory.regularEpiOfEpi _
    infer_instance

/-- **Levels (a) and (b).** A one-sorted model of `𝕋_A` in a topos of sheaves gives a
many-sorted model of `𝕋_B` there, whose flattening is its many-sorted decoding up to
isomorphism (`Categorical.exists_iso_flatten_iff`, through lean-pool's `regular_sheaf`). -/
theorem exists_modelB_of_isModel_TA {C : Type} [SmallCategory C] {J : GrothendieckTopology C}
    {M : CatStructure LA (Sheaf J Type)} (h : M.IsModel TA) :
    ∃ N : Categorical.ModelB (Sheaf J Type),
      Nonempty (N.toPreModelB.flatten ≅ decodeA M (isModel_TAPre h)) :=
  (Categorical.exists_iso_flatten_iff _).2 (decodeA_fd M h)

/-- `𝕋_A` and `𝕋_B` are Morita equivalent as soon as there are translations between their
one-sorted structures, natural in the topos and inverse to each other on models. -/
theorem moritaEquivalent_TA_TB_of_translations (t : SheafTranslation TA TB)
    (t' : SheafTranslation TB TA) (ht : t.IsInverse t') (ht' : t'.IsInverse t) :
    MoritaEquivalent TA TB := by
  obtain ⟨C, _, J, U, hU⟩ := exists_isClassifyingSite (L := LA) TA
  obtain ⟨D, _, K, V, hV⟩ := exists_isClassifyingSite (L := LB) TB
  exact moritaEquivalent_of_translations t t' ht ht' hU hV

end PaviotBridges.Paviot2026.ClassifyingMorita
