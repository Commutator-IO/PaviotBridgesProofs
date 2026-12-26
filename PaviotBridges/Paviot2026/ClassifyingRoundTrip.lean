/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import PaviotBridges.Paviot2026.ClassifyingEncode

/-!
# The encodings and the decodings are inverse to each other, and natural

Four properties of the encodings `encA`, `encB` (`Paviot2026.ClassifyingEncode`) and of the
decodings `decodeA`, `decodeB` (`Paviot2026.ClassifyingMorita`), each deduced from the same property
of lean-pool's encoding of a many-sorted signature.

## Main results

* `encA_congr`, `decodeA_congr`: both respect isomorphisms;
* `nonempty_decodeA_encA`, `encA_decodeA_isomorphic`: they are inverse to each other up to
  isomorphism (`ManySorted.nonempty_decodeCat_enc_iso`, `ManySorted.isomorphic_enc_decodeCat`);
* `nonempty_decodeA_map`, `encA_map`: they commute with the inverse image of a geometric morphism of
  sheaf topoi (`ManySorted.nonempty_map_decodeCat_iso`, `ManySorted.isomorphic_map_enc`);

and the same statements for `𝕋_B`.
-/

@[expose] public section

namespace PaviotBridges.Paviot2026.ClassifyingMorita

open CategoryTheory CategoryTheory.Limits LeanPool.ClassifyingTopoi
  PaviotBridges.Paviot2026.Classifying

universe v u

/-! ## Isomorphisms of models -/

section Models

variable {E : Type u} [Category.{v} E]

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

end Models

/-! ## `𝕋_A` -/

section A

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] [HasImages E] [HasCoproducts.{0} E]
  [FinitaryExtensive E]

/-- **Isomorphic structures of `𝕋_A` have isomorphic encodings.** -/
theorem encA_congr {N N' : Categorical.PreModelA E} (e : N ≅ N') :
    (encA N).Isomorphic (encA N') :=
  (isomorphic_enc (toMCatA.mapIso e)).reduct lhomA

/-- **Isomorphic one-sorted models of `𝕋_{A'}` have isomorphic decodings.** -/
theorem decodeA_congr {M M' : CatStructure LA E} (h : M.IsModel TAPre) (h' : M'.IsModel TAPre)
    (hM : M.Isomorphic M') : Nonempty (decodeA M h ≅ decodeA M' h') :=
  (nonempty_decodeCat_iso _ _ (hM.reduct lhomA')).map ofMCatA.mapIso

/-- **Decoding the encoding** of a structure of `𝕋_A` gives it back. -/
theorem nonempty_decodeA_encA (N : Categorical.PreModelA E) (h : (encA N).IsModel TAPre) :
    Nonempty (decodeA (encA N) h ≅ N) := by
  obtain ⟨e₁⟩ := nonempty_decodeCat_iso ((isModel_typing_iff_TAPre (encA N)).2 h)
    (toMCatA.obj N).isEncoding_enc.isModel_typing
    (encA_reduct N ▸ CatStructure.Isomorphic.refl _)
  obtain ⟨e₂⟩ := ManySorted.nonempty_decodeCat_enc_iso (toMCatA.obj N)
  exact ⟨ofMCatA.mapIso (e₁ ≪≫ e₂) ≪≫ ofToMCatA N⟩

/-- The isomorphism of `nonempty_decodeA_encA`. -/
noncomputable def decodeA_encA (N : Categorical.PreModelA E) :
    decodeA (encA N) (isModel_encA_TAPre N) ≅ N :=
  (nonempty_decodeA_encA N _).some

/-- **Encoding the decoding** of a one-sorted model of `𝕋_{A'}` gives it back. -/
theorem encA_decodeA_isomorphic (M : CatStructure LA E) (h : M.IsModel TAPre) :
    (encA (decodeA M h)).Isomorphic M := by
  have hM := ((isModel_typing_iff_TAPre M).2 h)
  have := ((isomorphic_enc (toOfMCatA (ManySorted.decodeCat hM))).trans
    (ManySorted.isomorphic_enc_decodeCat hM)).reduct lhomA
  rwa [reduct_reductA] at this

end A

section AMap

attribute [local instance high] Sheaf.instHasColimitsOfShape

variable {C C' : Type} [SmallCategory C] [SmallCategory C'] {J : GrothendieckTopology C}
  {K : GrothendieckTopology C'} (F : Sheaf J Type ⥤ Sheaf K Type) [PreservesFiniteLimits F]
  [F.IsLeftAdjoint]

/-- **Decoding commutes with inverse images**, for `𝕋_A`. -/
theorem nonempty_decodeA_map (M : CatStructure LA (Sheaf J Type)) (h : M.IsModel TAPre) :
    Nonempty (decodeA (M.map F) (h.map F) ≅ (decodeA M h).map F) := by
  have hM := ((isModel_typing_iff_TAPre M).2 h)
  obtain ⟨e₁⟩ := nonempty_decodeCat_iso ((isModel_typing_iff_TAPre (M.map F)).2 (h.map F))
    (hM.map_of_preserves F) (CatStructure.Isomorphic.refl _)
  obtain ⟨e₂⟩ := ManySorted.nonempty_map_decodeCat_iso F hM
  exact ⟨ofMCatA.mapIso (e₁ ≪≫ e₂.symm) ≪≫ ofMCatMapA F _⟩

/-- **Encoding commutes with inverse images**, for `𝕋_A`. -/
theorem encA_map (N : Categorical.PreModelA (Sheaf J Type)) :
    ((encA N).map F).Isomorphic (encA (N.map F)) :=
  ((ManySorted.isomorphic_map_enc F (toMCatA.obj N)).trans
    (isomorphic_enc (toMCatMapA F N))).reduct lhomA

end AMap

/-! ## `𝕋_B` -/

section B

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] [HasImages E] [HasCoproducts.{0} E]
  [FinitaryExtensive E]

/-- **Isomorphic structures of `𝕋_B` have isomorphic encodings.** -/
theorem encB_congr {N N' : Categorical.PreModelB E} (e : N ≅ N') :
    (encB N).Isomorphic (encB N') :=
  (isomorphic_enc (toMCatB.mapIso e)).reduct lhomB

/-- **Isomorphic one-sorted models of `𝕋_B` have isomorphic decodings.** -/
theorem decodeB_congr {M M' : CatStructure LB E} (h : M.IsModel TB) (h' : M'.IsModel TB)
    (hM : M.Isomorphic M') : Nonempty (decodeB M h ≅ decodeB M' h') :=
  (nonempty_decodeCat_iso _ _ (hM.reduct lhomB')).map ofMCatB.mapIso

/-- **Decoding the encoding** of a structure of `𝕋_B` gives it back. -/
theorem nonempty_decodeB_encB (N : Categorical.PreModelB E) (h : (encB N).IsModel TB) :
    Nonempty (decodeB (encB N) h ≅ N) := by
  obtain ⟨e₁⟩ := nonempty_decodeCat_iso (isModel_typingB h)
    (toMCatB.obj N).isEncoding_enc.isModel_typing
    (encB_reduct N ▸ CatStructure.Isomorphic.refl _)
  obtain ⟨e₂⟩ := ManySorted.nonempty_decodeCat_enc_iso (toMCatB.obj N)
  exact ⟨ofMCatB.mapIso (e₁ ≪≫ e₂) ≪≫ ofToMCatB N⟩

/-- The isomorphism of `nonempty_decodeB_encB`. -/
noncomputable def decodeB_encB (N : Categorical.PreModelB E) [Mono N.desig] [StrongEpi N.partMat] :
    decodeB (encB N) (isModel_encB N) ≅ N :=
  (nonempty_decodeB_encB N _).some

/-- **Encoding the decoding** of a one-sorted model of `𝕋_B` gives it back. -/
theorem encB_decodeB_isomorphic (M : CatStructure LB E) (h : M.IsModel TB) :
    (encB (decodeB M h)).Isomorphic M := by
  have hM := (isModel_typingB h)
  have := ((isomorphic_enc (toOfMCatB (ManySorted.decodeCat hM))).trans
    (ManySorted.isomorphic_enc_decodeCat hM)).reduct lhomB
  rwa [reduct_reductB] at this

end B

section BMap

attribute [local instance high] Sheaf.instHasColimitsOfShape

variable {C C' : Type} [SmallCategory C] [SmallCategory C'] {J : GrothendieckTopology C}
  {K : GrothendieckTopology C'} (F : Sheaf J Type ⥤ Sheaf K Type) [PreservesFiniteLimits F]
  [F.IsLeftAdjoint]

/-- **Decoding commutes with inverse images**, for `𝕋_B`. -/
theorem nonempty_decodeB_map (M : CatStructure LB (Sheaf J Type)) (h : M.IsModel TB) :
    Nonempty (decodeB (M.map F) (h.map F) ≅ (decodeB M h).map F) := by
  have hM := (isModel_typingB h)
  obtain ⟨e₁⟩ := nonempty_decodeCat_iso (isModel_typingB (h.map F))
    (hM.map_of_preserves F) (CatStructure.Isomorphic.refl _)
  obtain ⟨e₂⟩ := ManySorted.nonempty_map_decodeCat_iso F hM
  exact ⟨ofMCatB.mapIso (e₁ ≪≫ e₂.symm) ≪≫ ofMCatMapB F _⟩

/-- **Encoding commutes with inverse images**, for `𝕋_B`. -/
theorem encB_map (N : Categorical.PreModelB (Sheaf J Type)) :
    ((encB N).map F).Isomorphic (encB (N.map F)) :=
  ((ManySorted.isomorphic_map_enc F (toMCatB.obj N)).trans
    (isomorphic_enc (toMCatMapB F N))).reduct lhomB

end BMap

end PaviotBridges.Paviot2026.ClassifyingMorita
