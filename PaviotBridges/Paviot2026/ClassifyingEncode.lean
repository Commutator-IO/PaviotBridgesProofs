/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import PaviotBridges.Paviot2026.ClassifyingMorita

/-!
# The one-sorted encoding of a many-sorted model, in an extensive category

The converse of the decodings `decodeA` and `decodeB` of `Paviot2026.ClassifyingMorita`. A
many-sorted structure of `𝕋_A` (of `𝕋_B`) in a finitary extensive category `E` (every topos of
sheaves) becomes a one-sorted structure of `LA` (of `LB`) on the coproduct of its sorts. This is
lean-pool's `ManySorted.MCatStructure.enc`, read through `Paviot2026.ClassifyingManySorted`: the
sort predicates are the coproduct injections, each attribute is the attribute on its source sort and
the identity on the other sorts.

## Main results

* `encA`, `isModel_encA_TAPre`, `isModel_encA_iff`, `isModel_encA`: the encoding of a structure of
  `𝕋_A` is a model of `𝕋_{A'}`, and of `𝕋_A` exactly when the structure satisfies the FD;
* `encB`, `isModel_encB`: the encoding of a structure of `𝕋_B` whose `designation` is a
  monomorphism and whose `part_mat` is a strong epimorphism is a model of `𝕋_B`.

They follow from `ManySorted.isModel_enc_iff`: the encoding of `M` is a model of `T.enc` exactly
when `M` is a model of `T`.
-/

@[expose] public section

namespace PaviotBridges.Paviot2026.ClassifyingMorita

open CategoryTheory CategoryTheory.Limits LeanPool.ClassifyingTopoi
  PaviotBridges.Paviot2026.Classifying

universe v u

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] [HasImages E] [HasCoproducts.{0} E]
  [FinitaryExtensive E]

/-- **The encoding** of a many-sorted structure of `𝕋_A`: the coproduct of its sorts. -/
noncomputable def encA (N : Categorical.PreModelA E) : CatStructure LA E :=
  (toMCatA.obj N).enc.reduct lhomA

theorem encA_reduct (N : Categorical.PreModelA E) :
    (encA N).reduct lhomA' = (toMCatA.obj N).enc :=
  reduct_reductA' _

/-- **The encoding is a model of `𝕋_{A'}`.** -/
theorem isModel_encA_TAPre (N : Categorical.PreModelA E) : (encA N).IsModel TAPre := by
  rw [← isModel_typing_iff_TAPre, encA_reduct]
  exact (toMCatA.obj N).isEncoding_enc.isModel_typing

/-- **The encoding of a structure is a model of `𝕋_A` exactly when the structure satisfies the
FD.** -/
theorem isModel_encA_iff (N : Categorical.PreModelA E) : (encA N).IsModel TA ↔ N.FD := by
  rw [← isModel_enc_iff_TA, encA_reduct, ManySorted.isModel_enc_iff, isModel_msTA_iff]
  exact ⟨.of_iso (ofToMCatA N), .of_iso (ofToMCatA N).symm⟩

/-- **The encoding of a structure satisfying the FD is a model of `𝕋_A`.** -/
theorem isModel_encA (N : Categorical.PreModelA E) (hfd : N.FD) : (encA N).IsModel TA :=
  (isModel_encA_iff N).2 hfd

/-- **The encoding** of a many-sorted structure of `𝕋_B`: the coproduct of its sorts. -/
noncomputable def encB (N : Categorical.PreModelB E) : CatStructure LB E :=
  (toMCatB.obj N).enc.reduct lhomB

theorem encB_reduct (N : Categorical.PreModelB E) :
    (encB N).reduct lhomB' = (toMCatB.obj N).enc :=
  reduct_reductB' _

/-- **The encoding is a model of `𝕋_B`** when `designation` is a monomorphism and `part_mat` a
strong epimorphism. -/
theorem isModel_encB (N : Categorical.PreModelB E) [Mono N.desig] [StrongEpi N.partMat] :
    (encB N).IsModel TB := by
  rw [← isModel_enc_iff_TB, encB_reduct, ManySorted.isModel_enc_iff]
  have hd : attrMB (toMCatB.obj N) .desig = N.desig := attrMB_toMCatB N .desig
  have hp : attrMB (toMCatB.obj N) .partMat = N.partMat := attrMB_toMCatB N .partMat
  refine isModel_msTB ?_ ?_
  · change Mono (attrMB (toMCatB.obj N) .desig)
    exact hd ▸ inferInstanceAs (Mono N.desig)
  · change StrongEpi (attrMB (toMCatB.obj N) .partMat)
    exact hp ▸ inferInstanceAs (StrongEpi N.partMat)

end PaviotBridges.Paviot2026.ClassifyingMorita
