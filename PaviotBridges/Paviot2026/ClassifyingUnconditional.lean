/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import PaviotBridges.Paviot2026.ClassifyingRoundTrip

/-!
# `𝕋_A` and `𝕋_B` are Morita equivalent

The translations between the one-sorted structures of `𝕋_A` and `𝕋_B` in every topos of
sheaves: decode a one-sorted model into a many-sorted one, pass between `𝕋_A` and `𝕋_B` by
flattening (an equivalence, `Paviot2026.Categorical.flatten_isEquivalence`), and encode back.
With the round trips, the invariance under isomorphism and the naturality along inverse images
(`Paviot2026.ClassifyingRoundTrip`), they satisfy the hypotheses of
`moritaEquivalent_TA_TB_of_translations`.

## Main results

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
    obtain ⟨e⟩ := nonempty_decodeA_map F M (isModel_TAPre hM)
    refine (encB_map F _).trans (encB_congr ?_)
    exact liftBIso (Y := (liftB (decodeModelA M hM)).map F)
      (Categorical.PreModelB.flattenMapIso F (liftB (decodeModelA M hM)).toPreModelB ≪≫
        (Categorical.PreModelA.mapFunctor F).mapIso (liftB_flatten (decodeModelA M hM)) ≪≫
        e.symm)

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
    obtain ⟨e⟩ := nonempty_decodeB_map F P hP
    exact (encA_map F _).trans
      (encA_congr ((Categorical.PreModelB.flattenMapIso F _).symm ≪≫
        flattenIso e.symm))

/-- Going from `𝕋_A` to `𝕋_B` and back gives the model back. -/
theorem transAB_isInverse : transAB.IsInverse transBA := by
  intro D _ K M hM
  have key : ∀ (P : CatStructure LB (Sheaf K Type)) (hP : P.IsModel TB),
      P = encB (liftB (decodeModelA M hM)).toPreModelB → (trBA K P).Isomorphic M := by
    rintro P hP rfl
    rw [trBA_of_isModel K hP]
    obtain ⟨e⟩ := nonempty_decodeB_encB _ hP
    exact (encA_congr (flattenIso e ≪≫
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
