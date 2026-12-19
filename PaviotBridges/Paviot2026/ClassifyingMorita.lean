/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import PaviotBridges.Paviot2026.Classifying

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
* `sortSubA`, `attrA`, `decodeA`, `decodeModelA` and `sortSubB`, `attrB`, `decodeB`,
  `decodeModelB`: the many-sorted structure of a one-sorted structure of `LA` (of `LB`) in a
  category with finite limits and images. The sorts are the images of the sort predicates, the
  attributes their restrictions, which exist by the typing axioms.

## Main results

Level (c), the reduction:
* `nonempty_equivalence_of_translations`, `moritaEquivalent_of_translations`: two translations
  inverse to each other on models give an equivalence between the topoi of sheaves on any
  classifying sites of `T` and `T'`, hence a Morita equivalence. The proof follows lean-pool's
  `IsClassifyingSite.exists_equivalence`, the case of the identity translation;
* `moritaEquivalent_TA_TB_of_translations`: `MoritaEquivalent TA TB`, given such translations
  between `TA` and `TB`.

Level (b), decoding, read through lean-pool's interpretation of formulas by subobjects (meets,
pullbacks of images, equalizers, images along projections):
* `decodeA_fd`: the decoding of a one-sorted model of `TA` satisfies the FD, so it is a `ModelA`
  (`decodeModelA`); `exists_modelB_of_isModel_TA`: in a topos of sheaves it is the flattening of a
  `ModelB`;
* `decodeB_desig_mono` (axiom `inj`) and `decodeB_partMat_epi` (axiom `surj`, an existential read
  as an image): the decoding of a one-sorted model of `TB` is a `ModelB` in a topos of sheaves
  (`decodeModelB`), where every epimorphism is effective.

## What is not proved

The translations `SheafTranslation TA TB` and `SheafTranslation TB TA` are not built, so
`MoritaEquivalent TA TB` is still conditional. What remains:

* the encoding of a many-sorted model as a one-sorted structure, with carrier the coproduct of the
  sorts, the attributes extended by the identity outside their source sort and the coprojections
  as sort predicates, and the proof that it is a model of `TA` (of `TB`). The axioms `exh` and
  `disj` need the coproducts of a topos of sheaves to be disjoint, which Mathlib provides
  (`FinitaryExtensive (Sheaf J (Type w))`);
* the round trips. Decoding an encoding gives back the many-sorted model, since the image of a
  coprojection, a monomorphism, is itself. Encoding a decoding gives back the one-sorted model
  only if a family of pairwise disjoint subobjects whose union is everything presents its
  ambient object as their coproduct. In Lean, the missing lemma is:
  `IsIso (Sigma.desc fun i => (S i).arrow)` for a finite family `S : ι → Subobject X` in an
  extensive, balanced category with images, given `Pairwise fun i j => S i ⊓ S j = ⊥` and
  `imageSubobject (Sigma.desc fun i => (S i).arrow) = ⊤`. It was not found in Mathlib;
* naturality (`SheafTranslation.map`): decoding commutes with inverse images, by lean-pool's
  `imageSubobject_map_comp`. This needs the image of a many-sorted model under a functor, which
  `Paviot2026.Categorical` does not define. The inverse of flattening commutes with inverse
  images, since an exact functor preserves effective epi-mono factorisations. Encoding commutes
  with them, since a left adjoint preserves coproducts;
* `SheafTranslation.congr`: isomorphic one-sorted models have isomorphic decodings.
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

/-! ## Level (b): the many-sorted model of a one-sorted model of `𝕋_A`, in a category -/

section DecodeA

variable {E : Type u} [Category.{v} E]

/-- A morphism into the first power `X¹` is determined by its component. -/
theorem pow_one_ext {X Z : E} [HasProduct fun _ : Fin 1 => X] {f g : Z ⟶ ∏ᶜ fun _ : Fin 1 => X}
    (h : f ≫ Pi.π _ 0 = g ≫ Pi.π _ 0) : f = g := by
  ext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact h

/-- The tuple of the single projection of `X¹` is the identity. -/
theorem piLift_pi_zero (X : E) [HasProduct fun _ : Fin 1 => X] :
    (Pi.lift fun _ : Fin 1 => Pi.π (fun _ : Fin 1 => X) 0) = 𝟙 _ :=
  pow_one_ext (by simp)

/-- Composing with a one-element tuple of projections. -/
theorem comp_piLift_pi {X Z : E} {n : ℕ} [HasProduct fun _ : Fin n => X]
    [HasProduct fun _ : Fin 1 => X] (p : Z ⟶ ∏ᶜ fun _ : Fin n => X) (i : Fin n) :
    p ≫ (Pi.lift fun _ : Fin 1 => Pi.π (fun _ : Fin n => X) i) =
      Pi.lift fun _ : Fin 1 => p ≫ Pi.π (fun _ : Fin n => X) i :=
  pow_one_ext (by simp)

/-- A morphism `g : A ⟶ T` into a subobject is an epimorphism when `T` lies below the image of
`g` followed by the inclusion of `T`. -/
theorem epi_of_le_imageSubobject [HasImages E] [HasEqualizers E] {A X : E} {T : Subobject X}
    (g : A ⟶ (T : E)) (hT : T ≤ imageSubobject (g ≫ T.arrow)) : Epi g := by
  have hI : imageSubobject (g ≫ T.arrow) ≤ T := imageSubobject_le _ g rfl
  have hfac : factorThruImageSubobject (g ≫ T.arrow) ≫ Subobject.ofLE _ _ hI = g := by
    rw [← cancel_mono T.arrow, Category.assoc, Subobject.ofLE_arrow, imageSubobject_arrow_comp]
  have hsplit : Subobject.ofLE _ _ hT ≫ Subobject.ofLE _ _ hI = 𝟙 _ := by
    rw [← cancel_mono T.arrow, Category.assoc, Subobject.ofLE_arrow, Subobject.ofLE_arrow,
      Category.id_comp]
  have : IsSplitEpi (Subobject.ofLE _ _ hI) := IsSplitEpi.mk' ⟨_, hsplit⟩
  rw [← hfac]
  infer_instance

variable [HasFiniteLimits E] [HasImages E] (M : CatStructure LA E)

/-- The sort `s` of a one-sorted structure of `LA`: the image of the sort predicate, a subobject
of `A¹`. -/
noncomputable abbrev sortSubA (s : ASort) : Subobject (M.pow 1) :=
  imageSubobject (M.relMap (ARel.is s : LA.Relations 1)).hom

omit [HasImages E] in
/-- A variable is interpreted by its projection. -/
theorem termMap_vA {n : ℕ} (i : Fin n) : M.termMap (vA i) = Pi.π _ i :=
  rfl

omit [HasImages E] in
/-- An attribute applied to a variable. -/
theorem termMap_apA (g : AFunc 1) {n : ℕ} (i : Fin n) :
    M.termMap (apA g (vA i)) =
      (Pi.lift fun _ : Fin 1 => Pi.π (fun _ : Fin n => M.carrier) i) ≫
        M.funMap (g : LA.Functions 1) :=
  rfl

variable [HasCoproducts.{0} E]

/-- "`t` is of sort `s`" is the pullback of the sort along `t`. -/
theorem interp_isA (s : ASort) {n : ℕ} (t : LA.Term (Fin n)) :
    M.interp (isA s t) =
      (Subobject.pullback (Pi.lift fun _ : Fin 1 => M.termMap t)).obj (sortSubA M s) :=
  rfl

variable {M}

/-- The typing axiom `ty f`: the attribute `f` maps the sort of parts into its target sort. -/
theorem sortSubA_le (h : M.IsModel TAPre) (f : AFunc 1) :
    sortSubA M .part ≤ (Subobject.pullback (Pi.lift fun _ : Fin 1 =>
      M.funMap (f : LA.Functions 1))).obj (sortSubA M f.target) := by
  have hf := h _ (Set.mem_range_self (AAx.ty f))
  change M.interp (isA .part (vA (0 : Fin 1))) ≤
    M.interp (isA f.target (apA f (vA (0 : Fin 1)))) at hf
  rwa [interp_isA, interp_isA, termMap_vA, piLift_pi_zero, Subobject.pullback_id, termMap_apA,
    piLift_pi_zero, Category.id_comp] at hf

variable (M)

/-- An attribute restricted to the sort of parts, with values in its target sort. -/
noncomputable def attrA (h : M.IsModel TAPre) (f : AFunc 1) :
    (sortSubA M .part : E) ⟶ (sortSubA M f.target : E) :=
  Subobject.ofLE _ _ (sortSubA_le h f) ≫ Subobject.pullbackπ _ _

/-- The restricted attribute is the attribute on the underlying subobjects. -/
theorem attrA_arrow (h : M.IsModel TAPre) (f : AFunc 1) :
    attrA M h f ≫ (sortSubA M f.target).arrow =
      (sortSubA M .part).arrow ≫ Pi.lift fun _ : Fin 1 => M.funMap (f : LA.Functions 1) := by
  rw [attrA, Category.assoc, (Subobject.isPullback _ _).w, ← Category.assoc,
    Subobject.ofLE_arrow]

/-- The attribute on a part, through the restricted attribute. -/
theorem arrow_funMap (h : M.IsModel TAPre) (f : AFunc 1) :
    (sortSubA M .part).arrow ≫ M.funMap (f : LA.Functions 1) =
      attrA M h f ≫ (sortSubA M f.target).arrow ≫ Pi.π _ 0 := by
  rw [← Category.assoc, attrA_arrow]
  simp

/-- Two parts with the same restricted attribute have the same attribute. -/
theorem funMap_eq_of_attrA_eq (h : M.IsModel TAPre) (f : AFunc 1) {Z : E}
    (c c' : Z ⟶ (sortSubA M .part : E)) (hc : c ≫ attrA M h f = c' ≫ attrA M h f) :
    c ≫ (sortSubA M .part).arrow ≫ M.funMap (f : LA.Functions 1) =
      c' ≫ (sortSubA M .part).arrow ≫ M.funMap (f : LA.Functions 1) := by
  rw [arrow_funMap M h, reassoc_of% hc]

/-- Two parts with the same attribute have the same restricted attribute. -/
theorem attrA_eq_of_funMap_eq (h : M.IsModel TAPre) (f : AFunc 1) {Z : E}
    (c c' : Z ⟶ (sortSubA M .part : E))
    (hc : c ≫ (sortSubA M .part).arrow ≫ M.funMap (f : LA.Functions 1) =
      c' ≫ (sortSubA M .part).arrow ≫ M.funMap (f : LA.Functions 1)) :
    c ≫ attrA M h f = c' ≫ attrA M h f := by
  refine (cancel_mono (sortSubA M f.target).arrow).1 (pow_one_ext ?_)
  simpa only [Category.assoc, ← arrow_funMap M h] using hc

/-- **Level (b), decoding.** The many-sorted structure of a one-sorted model of `𝕋_{A'}` in a
category: the sorts are the subobjects cut out by the sort predicates, the attributes their
restrictions (by the typing axioms). -/
noncomputable def decodeA (h : M.IsModel TAPre) : Categorical.PreModelA E where
  Part := sortSubA M .part
  Str := sortSubA M .str
  Re := sortSubA M .re
  pid := attrA M h .pid
  pname := attrA M h .pname
  matDesig := attrA M h .matDesig
  manuf := attrA M h .manuf
  matDensity := attrA M h .matDensity
  mass := attrA M h .mass

/-- A model of `𝕋_A` is a model of `𝕋_{A'}`. -/
theorem isModel_TAPre {M : CatStructure LA E} (h : M.IsModel TA) : M.IsModel TAPre :=
  fun σ hσ => h σ (TAPre_subset_TA hσ)

/-- **Level (b), decoding.** The many-sorted structure of a one-sorted model of `𝕋_A` satisfies
the FD: the FD sequent, read through the interpretation of `∧`, of the sort predicates and of
`=` as meets, pullbacks of images and equalizers. -/
theorem decodeA_fd (h : M.IsModel TA) : (decodeA M (isModel_TAPre h)).FD := by
  refine fun Z (x y : Z ⟶ (sortSubA M .part : E)) hxy => ?_
  have h' := isModel_TAPre h
  have hle := h fdSeq (Set.mem_insert _ _)
  change M.interp (isA .part (vA (0 : Fin 2))) ⊓ (M.interp (isA .part (vA (1 : Fin 2))) ⊓
      equalizerSubobject (M.termMap (apA .matDesig (vA (0 : Fin 2))))
        (M.termMap (apA .matDesig (vA (1 : Fin 2))))) ≤
    equalizerSubobject (M.termMap (apA .matDensity (vA (0 : Fin 2))))
      (M.termMap (apA .matDensity (vA (1 : Fin 2)))) at hle
  let P := sortSubA M .part
  obtain ⟨p, hp0, hp1⟩ : ∃ p : Z ⟶ M.pow 2, p ≫ Pi.π _ 0 = x ≫ P.arrow ≫ Pi.π _ 0 ∧
      p ≫ Pi.π _ 1 = y ≫ P.arrow ≫ Pi.π _ 0 :=
    ⟨Pi.lift ![x ≫ P.arrow ≫ Pi.π _ 0, y ≫ P.arrow ≫ Pi.π _ 0], by simp, by simp⟩
  have hpx : (Pi.lift fun _ : Fin 1 => p ≫ Pi.π _ (0 : Fin 2)) = x ≫ P.arrow :=
    pow_one_ext (by simp [hp0])
  have hpy : (Pi.lift fun _ : Fin 1 => p ≫ Pi.π _ (1 : Fin 2)) = y ≫ P.arrow :=
    pow_one_ext (by simp [hp1])
  have hsort (i : Fin 2) (c : Z ⟶ (P : E))
      (hc : (Pi.lift fun _ : Fin 1 => p ≫ Pi.π _ i) = c ≫ P.arrow) :
      (M.interp (isA .part (vA i))).Factors p := by
    rw [interp_isA]
    have w : c ≫ P.arrow = p ≫ Pi.lift fun _ : Fin 1 => M.termMap (vA i) := by
      rw [← hc]
      exact pow_one_ext (by simp [termMap_vA])
    rw [← (Subobject.isPullback _ P).lift_snd c p w]
    exact Subobject.factors_comp_arrow _
  have hg (g : AFunc 1) (i : Fin 2) (c : Z ⟶ (P : E))
      (hc : (Pi.lift fun _ : Fin 1 => p ≫ Pi.π _ i) = c ≫ P.arrow) :
      p ≫ M.termMap (apA g (vA i)) = c ≫ P.arrow ≫ M.funMap (g : LA.Functions 1) := by
    rw [termMap_apA, ← Category.assoc, comp_piLift_pi, hc, Category.assoc]
  have hdesig : p ≫ M.termMap (apA .matDesig (vA (0 : Fin 2))) =
      p ≫ M.termMap (apA .matDesig (vA (1 : Fin 2))) := by
    rw [hg _ 0 x hpx, hg _ 1 y hpy]
    exact funMap_eq_of_attrA_eq M h' .matDesig x y hxy
  have hfac := Subobject.factors_of_le p hle ((Subobject.inf_factors _).2
    ⟨hsort 0 x hpx, (Subobject.inf_factors _).2
      ⟨hsort 1 y hpy, equalizerSubobject_factors _ _ p hdesig⟩⟩)
  have hdens : p ≫ M.termMap (apA .matDensity (vA (0 : Fin 2))) =
      p ≫ M.termMap (apA .matDensity (vA (1 : Fin 2))) := by
    rw [← Subobject.factorThru_arrow _ p hfac]
    simp only [Category.assoc]
    exact Subobject.factorThru _ p hfac ≫= equalizerSubobject_arrow_comp _ _
  exact attrA_eq_of_funMap_eq M h' .matDensity x y
    ((hg _ 0 x hpx).symm.trans (hdens.trans (hg _ 1 y hpy)))

/-- **Level (b), decoding.** A one-sorted model of `𝕋_A` in a category gives a many-sorted model
of `𝕋_A` in the sense of `Paviot2026.Categorical`. -/
noncomputable def decodeModelA (h : M.IsModel TA) : Categorical.ModelA E where
  toPreModelA := decodeA M (isModel_TAPre h)
  fd := decodeA_fd M h

end DecodeA

/-! ## Level (b): the many-sorted model of a one-sorted model of `𝕋_B`, in a category -/

section DecodeB

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] [HasImages E] (M : CatStructure LB E)

/-- The sort `s` of a one-sorted structure of `LB`: the image of the sort predicate, a subobject
of `A¹`. -/
noncomputable abbrev sortSubB (s : BSort) : Subobject (M.pow 1) :=
  imageSubobject (M.relMap (BRel.is s : LB.Relations 1)).hom

omit [HasImages E] in
/-- A variable is interpreted by its projection. -/
theorem termMap_vB {n : ℕ} (i : Fin n) : M.termMap (vB i) = Pi.π _ i :=
  rfl

omit [HasImages E] in
/-- An attribute applied to a variable. -/
theorem termMap_apB (g : BFunc 1) {n : ℕ} (i : Fin n) :
    M.termMap (apB g (vB i)) =
      (Pi.lift fun _ : Fin 1 => Pi.π (fun _ : Fin n => M.carrier) i) ≫
        M.funMap (g : LB.Functions 1) :=
  rfl

variable [HasCoproducts.{0} E]

/-- "`t` is of sort `s`" is the pullback of the sort along `t`. -/
theorem interp_isB (s : BSort) {n : ℕ} (t : LB.Term (Fin n)) :
    M.interp (isB s t) =
      (Subobject.pullback (Pi.lift fun _ : Fin 1 => M.termMap t)).obj (sortSubB M s) :=
  rfl

variable {M}

/-- The typing axiom `ty f`: the attribute `f` maps its source sort into its target sort. -/
theorem sortSubB_le (h : M.IsModel TB) (f : BFunc 1) :
    sortSubB M f.source ≤ (Subobject.pullback (Pi.lift fun _ : Fin 1 =>
      M.funMap (f : LB.Functions 1))).obj (sortSubB M f.target) := by
  have hf := h _ (Set.mem_range_self (BAx.ty f))
  change M.interp (isB f.source (vB (0 : Fin 1))) ≤
    M.interp (isB f.target (apB f (vB (0 : Fin 1)))) at hf
  rwa [interp_isB, interp_isB, termMap_vB, piLift_pi_zero, Subobject.pullback_id, termMap_apB,
    piLift_pi_zero, Category.id_comp] at hf

variable (M)

/-- An attribute restricted to its source sort, with values in its target sort. -/
noncomputable def attrB (h : M.IsModel TB) (f : BFunc 1) :
    (sortSubB M f.source : E) ⟶ (sortSubB M f.target : E) :=
  Subobject.ofLE _ _ (sortSubB_le h f) ≫ Subobject.pullbackπ _ _

/-- The restricted attribute is the attribute on the underlying subobjects. -/
theorem attrB_arrow (h : M.IsModel TB) (f : BFunc 1) :
    attrB M h f ≫ (sortSubB M f.target).arrow =
      (sortSubB M f.source).arrow ≫ Pi.lift fun _ : Fin 1 => M.funMap (f : LB.Functions 1) := by
  rw [attrB, Category.assoc, (Subobject.isPullback _ _).w, ← Category.assoc,
    Subobject.ofLE_arrow]

/-- The attribute on an element of its source sort, through the restricted attribute. -/
theorem arrow_funMapB (h : M.IsModel TB) (f : BFunc 1) :
    (sortSubB M f.source).arrow ≫ M.funMap (f : LB.Functions 1) =
      attrB M h f ≫ (sortSubB M f.target).arrow ≫ Pi.π _ 0 := by
  rw [← Category.assoc, attrB_arrow]
  simp

/-- Two elements with the same restricted attribute have the same attribute. -/
theorem funMap_eq_of_attrB_eq (h : M.IsModel TB) (f : BFunc 1) {Z : E}
    (c c' : Z ⟶ (sortSubB M f.source : E)) (hc : c ≫ attrB M h f = c' ≫ attrB M h f) :
    c ≫ (sortSubB M f.source).arrow ≫ M.funMap (f : LB.Functions 1) =
      c' ≫ (sortSubB M f.source).arrow ≫ M.funMap (f : LB.Functions 1) := by
  rw [arrow_funMapB M h, reassoc_of% hc]

/-- **Level (b), decoding.** The many-sorted structure of a one-sorted model of `𝕋_B` in a
category: the sorts are the subobjects cut out by the sort predicates, the attributes their
restrictions (by the typing axioms). -/
noncomputable def decodeB (h : M.IsModel TB) : Categorical.PreModelB E where
  Part := sortSubB M .part
  Mat := sortSubB M .mat
  Str := sortSubB M .str
  Re := sortSubB M .re
  pid := attrB M h .pid
  pname := attrB M h .pname
  manuf := attrB M h .manuf
  mass := attrB M h .mass
  partMat := attrB M h .partMat
  desig := attrB M h .desig
  dens := attrB M h .dens

/-- **Level (b), decoding.** In the many-sorted structure of a one-sorted model of `𝕋_B`,
`designation` is a monomorphism: the axiom `inj`, read through the interpretation of `∧`, of the
sort predicates and of `=`. -/
theorem decodeB_desig_mono (h : M.IsModel TB) : Mono (decodeB M h).desig := by
  refine ⟨fun {Z} (x y : Z ⟶ (sortSubB M .mat : E)) hxy => ?_⟩
  have hle := h _ (Set.mem_range_self BAx.inj)
  change M.interp (isB .mat (vB (0 : Fin 2))) ⊓ (M.interp (isB .mat (vB (1 : Fin 2))) ⊓
      equalizerSubobject (M.termMap (apB .desig (vB (0 : Fin 2))))
        (M.termMap (apB .desig (vB (1 : Fin 2))))) ≤
    equalizerSubobject (M.termMap (vB (0 : Fin 2))) (M.termMap (vB (1 : Fin 2))) at hle
  let Q := sortSubB M .mat
  obtain ⟨p, hp0, hp1⟩ : ∃ p : Z ⟶ M.pow 2, p ≫ Pi.π _ 0 = x ≫ Q.arrow ≫ Pi.π _ 0 ∧
      p ≫ Pi.π _ 1 = y ≫ Q.arrow ≫ Pi.π _ 0 :=
    ⟨Pi.lift ![x ≫ Q.arrow ≫ Pi.π _ 0, y ≫ Q.arrow ≫ Pi.π _ 0], by simp, by simp⟩
  have hpx : (Pi.lift fun _ : Fin 1 => p ≫ Pi.π _ (0 : Fin 2)) = x ≫ Q.arrow :=
    pow_one_ext (by simp [hp0])
  have hpy : (Pi.lift fun _ : Fin 1 => p ≫ Pi.π _ (1 : Fin 2)) = y ≫ Q.arrow :=
    pow_one_ext (by simp [hp1])
  have hsort (i : Fin 2) (c : Z ⟶ (Q : E))
      (hc : (Pi.lift fun _ : Fin 1 => p ≫ Pi.π _ i) = c ≫ Q.arrow) :
      (M.interp (isB .mat (vB i))).Factors p := by
    rw [interp_isB]
    have w : c ≫ Q.arrow = p ≫ Pi.lift fun _ : Fin 1 => M.termMap (vB i) := by
      rw [← hc]
      exact pow_one_ext (by simp [termMap_vB])
    rw [← (Subobject.isPullback _ Q).lift_snd c p w]
    exact Subobject.factors_comp_arrow _
  have hg (i : Fin 2) (c : Z ⟶ (Q : E))
      (hc : (Pi.lift fun _ : Fin 1 => p ≫ Pi.π _ i) = c ≫ Q.arrow) :
      p ≫ M.termMap (apB .desig (vB i)) =
        c ≫ Q.arrow ≫ M.funMap (BFunc.desig : LB.Functions 1) := by
    rw [termMap_apB, ← Category.assoc, comp_piLift_pi, hc, Category.assoc]
  have hdesig : p ≫ M.termMap (apB .desig (vB (0 : Fin 2))) =
      p ≫ M.termMap (apB .desig (vB (1 : Fin 2))) := by
    rw [hg 0 x hpx, hg 1 y hpy]
    exact funMap_eq_of_attrB_eq M h .desig x y hxy
  have hfac := Subobject.factors_of_le p hle ((Subobject.inf_factors _).2
    ⟨hsort 0 x hpx, (Subobject.inf_factors _).2
      ⟨hsort 1 y hpy, equalizerSubobject_factors _ _ p hdesig⟩⟩)
  have h01 : p ≫ M.termMap (vB (0 : Fin 2)) = p ≫ M.termMap (vB (1 : Fin 2)) := by
    rw [← Subobject.factorThru_arrow _ p hfac]
    simp only [Category.assoc]
    exact Subobject.factorThru _ p hfac ≫= equalizerSubobject_arrow_comp _ _
  rw [termMap_vB, termMap_vB, hp0, hp1] at h01
  exact (cancel_mono Q.arrow).1 (pow_one_ext (by simpa only [Category.assoc] using h01))

/-- **Level (b), decoding.** In the many-sorted structure of a one-sorted model of `𝕋_B`,
`part_mat` is an epimorphism: the axiom `surj`, read through the interpretation of `∃` as an
image. -/
theorem decodeB_partMat_epi (h : M.IsModel TB) : Epi (decodeB M h).partMat := by
  have hle := h _ (Set.mem_range_self BAx.surj)
  change M.interp (isB .mat (vB (0 : Fin 1))) ≤
    (Subobject.exists (Pi.lift fun i : Fin 1 => Pi.π (fun _ : Fin 2 => M.carrier) i.castSucc)).obj
      (M.interp (isB .part (vB (1 : Fin 2))) ⊓
        equalizerSubobject (M.termMap (apB .partMat (vB (1 : Fin 2))))
          (M.termMap (vB (0 : Fin 2)))) at hle
  rw [interp_isB, termMap_vB, piLift_pi_zero, Subobject.pullback_id,
    Subobject.exists_eq_imageSubobject] at hle
  obtain ⟨S, hS⟩ : ∃ S : Subobject (M.pow 2), S = M.interp (isB .part (vB (1 : Fin 2))) ⊓
      equalizerSubobject (M.termMap (apB .partMat (vB (1 : Fin 2))))
        (M.termMap (vB (0 : Fin 2))) := ⟨_, rfl⟩
  rw [← hS] at hle
  have hSP : S ≤ (Subobject.pullback (Pi.lift fun _ : Fin 1 => M.termMap (vB (1 : Fin 2)))).obj
      (sortSubB M BFunc.partMat.source) := by
    rw [hS]
    exact inf_le_left
  have hSE : S ≤ equalizerSubobject (M.termMap (apB .partMat (vB (1 : Fin 2))))
      (M.termMap (vB (0 : Fin 2))) := by
    rw [hS]
    exact inf_le_right
  obtain ⟨a, ha⟩ := exists_comp_of_le_pullback hSP
  have heq : S.arrow ≫ M.termMap (apB .partMat (vB (1 : Fin 2))) =
      S.arrow ≫ M.termMap (vB (0 : Fin 2)) := by
    rw [← Subobject.ofLE_arrow hSE]
    simp only [Category.assoc]
    exact Subobject.ofLE _ _ hSE ≫= equalizerSubobject_arrow_comp _ _
  have hπ : (Pi.lift fun i : Fin 1 => Pi.π (fun _ : Fin 2 => M.carrier) i.castSucc) ≫
      Pi.π (fun _ : Fin 1 => M.carrier) 0 = Pi.π (fun _ : Fin 2 => M.carrier) 0 :=
    Pi.lift_comp_π _ _
  have hcomp : (a ≫ attrB M h .partMat) ≫ (sortSubB M BFunc.partMat.target).arrow =
      S.arrow ≫ Pi.lift fun i : Fin 1 => Pi.π (fun _ : Fin 2 => M.carrier) i.castSucc := by
    refine pow_one_ext ?_
    calc ((a ≫ attrB M h .partMat) ≫ (sortSubB M BFunc.partMat.target).arrow) ≫ Pi.π _ 0
        = (a ≫ (sortSubB M BFunc.partMat.source).arrow) ≫
            M.funMap (BFunc.partMat : LB.Functions 1) := by
          simp only [Category.assoc, ← arrow_funMapB M h]
      _ = S.arrow ≫ M.termMap (apB .partMat (vB (1 : Fin 2))) := by
          rw [← ha, Category.assoc, termMap_apB, termMap_vB]
      _ = S.arrow ≫ Pi.π _ 0 := by
          rw [heq, termMap_vB]
      _ = (S.arrow ≫ Pi.lift fun i : Fin 1 =>
            Pi.π (fun _ : Fin 2 => M.carrier) i.castSucc) ≫ Pi.π _ 0 := by
          rw [Category.assoc, hπ]
  have hT : sortSubB M BFunc.partMat.target ≤
      imageSubobject ((a ≫ attrB M h .partMat) ≫ (sortSubB M BFunc.partMat.target).arrow) := by
    rw [hcomp]
    exact hle
  have := epi_of_le_imageSubobject _ hT
  exact epi_of_epi a (attrB M h .partMat)

end DecodeB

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
