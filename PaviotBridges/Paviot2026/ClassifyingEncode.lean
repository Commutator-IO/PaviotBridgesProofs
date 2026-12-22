/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import PaviotBridges.Paviot2026.ClassifyingMorita
public import LeanPool.ToposTheoreticBridges.DisjointCover

/-!
# The one-sorted encoding of a many-sorted model, in an extensive category

The converse of the decodings `decodeA` and `decodeB` of `Paviot2026.ClassifyingMorita`. A
many-sorted structure of `𝕋_A` (of `𝕋_B`) in a finitary extensive category `E` (every topos of
sheaves) becomes a one-sorted structure of `LA` (of `LB`) on the coproduct of its sorts: the sort
predicates are the coproduct injections, each attribute is the attribute on its source sort and
the identity on the other sorts.

## Main results

* `encA`, `isModel_encA_TAPre`, `isModel_encA`: the encoding of a structure of `𝕋_A` is a model of
  `𝕋_{A'}`, and of `𝕋_A` when it satisfies the FD;
* `encB`, `isModel_encB`: the encoding of a structure of `𝕋_B` whose `designation` is a
  monomorphism and whose `part_mat` is a strong epimorphism is a model of `𝕋_B`.

The sort axioms `exh` and `disj` hold because the injections of a finite coproduct cover it and
are pairwise disjoint in an extensive category; the axiom `surj` is read through the
interpretation of `∃` as an image, the image of a strong epimorphism followed by a monomorphism
being that monomorphism.
-/

@[expose] public section

namespace PaviotBridges.Paviot2026.ClassifyingMorita

open CategoryTheory CategoryTheory.Limits LeanPool.ClassifyingTopoi
  PaviotBridges.Paviot2026.Classifying

universe v u

instance : Finite ASort :=
  Finite.of_surjective (fun i : Fin 3 => ![ASort.part, .str, .re] i) fun s => by
    cases s
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

instance : Finite BSort :=
  Finite.of_surjective (fun i : Fin 4 => ![BSort.part, .mat, .str, .re] i) fun s => by
    cases s
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

/-! ## Generalities -/

section Generic

variable {E : Type u} [Category.{v} E]

/-- The isomorphism `X ⟶ X¹`. -/
noncomputable abbrev toPowOne (X : E) [HasProduct fun _ : Fin 1 => X] :
    X ⟶ ∏ᶜ fun _ : Fin 1 => X :=
  Pi.lift fun _ => 𝟙 X

instance (X : E) [HasProduct fun _ : Fin 1 => X] : IsIso (toPowOne X) :=
  ⟨⟨Pi.π _ 0, by simp, pow_one_ext (by simp)⟩⟩

/-- The projection `Pi.π _ 0` is the inverse of `toPowOne`. -/
@[reassoc]
theorem toPowOne_comp_π (X : E) [HasProduct fun _ : Fin 1 => X] :
    toPowOne X ≫ Pi.π (fun _ : Fin 1 => X) 0 = 𝟙 X := by
  simp

/-- A one-element tuple followed by its projection. -/
theorem piLift_comp_π_zero_assoc {X Y Z : E} [HasProduct fun _ : Fin 1 => X] (p : Z ⟶ X)
    (h : X ⟶ Y) : (Pi.lift fun _ : Fin 1 => p) ≫ Pi.π (fun _ : Fin 1 => X) 0 ≫ h = p ≫ h := by
  simp

/-- In an extensive category the injections of a finite coproduct are monomorphisms, whatever
the instance providing the coproduct. -/
instance mono_sigma_ι [FinitaryExtensive E] {ι : Type} [Finite ι] (X : ι → E) [HasCoproduct X]
    (i : ι) : Mono (Sigma.ι X i) :=
  FinitaryExtensive.mono_ι (coproductIsCoproduct X) ⟨i⟩

/-- A subobject lies below `Q` when everything factoring through it factors through `Q`. -/
theorem le_of_forall_factors {X : E} {P Q : Subobject X}
    (h : ∀ {Z : E} (z : Z ⟶ X), P.Factors z → Q.Factors z) : P ≤ Q :=
  Subobject.le_of_factors (h _ (Subobject.factors_self P))

/-- Factoring through the pullback, along `g`, of the subobject `A ⟶ X ≅ X¹`. -/
theorem factors_pullback_mk_toPowOne [HasPullbacks E] {A X W Z : E}
    [HasProduct fun _ : Fin 1 => X] (m : A ⟶ X) [Mono m] (g : W ⟶ X) (z : Z ⟶ W) :
    ((Subobject.pullback (Pi.lift fun _ : Fin 1 => g)).obj
      (Subobject.mk (m ≫ toPowOne X))).Factors z ↔ ∃ w : Z ⟶ A, w ≫ m = z ≫ g := by
  rw [Limits.pullback_factors_iff]
  constructor
  · intro hf
    refine ⟨Subobject.factorThru _ _ hf ≫ (Subobject.underlyingIso (m ≫ toPowOne X)).hom, ?_⟩
    have h := Subobject.factorThru_arrow _ _ hf
    rw [← Subobject.underlyingIso_hom_comp_eq_mk (m ≫ toPowOne X)] at h
    have h' := h =≫ Pi.π _ 0
    simp only [Category.assoc, Pi.lift_comp_π, Category.comp_id] at h'
    simpa only [Category.assoc] using h'
  · rintro ⟨w, hw⟩
    have : z ≫ (Pi.lift fun _ : Fin 1 => g) = w ≫ m ≫ toPowOne X :=
      pow_one_ext (by simp [← hw])
    rw [this]
    exact Subobject.factors_of_factors_right w (Subobject.mk_factors_self _)

/-- A subobject whose object maps to the (strict) initial object is `⊥`. -/
theorem le_bot_of_hom [HasInitial E] [HasStrictInitialObjects E] {X : E} (P : Subobject X)
    (u : (P : E) ⟶ ⊥_ E) : P ≤ ⊥ :=
  Subobject.le_of_comm (u ≫ Subobject.botCoeIsoInitial.inv)
    ((IsInitial.ofStrict u initialIsInitial).hom_ext _ _)

/-- The image of a strong epimorphism `e` followed by a monomorphism `m` lies below the image of
`S ⟶ X ⟶ Y` as soon as `e ≫ m` factors through `S`. -/
theorem mk_le_imageSubobject_of_strongEpi [HasImages E] {A B X Y : E} (e : A ⟶ B) [StrongEpi e]
    (m : B ⟶ Y) (_ : Mono m) (S : Subobject X) (g : X ⟶ Y)
    (hS : ∃ k : A ⟶ (S : E), k ≫ S.arrow ≫ g = e ≫ m) :
    Subobject.mk m ≤ imageSubobject (S.arrow ≫ g) := by
  obtain ⟨k, hk⟩ := hS
  rw [← imageSubobject_strongEpi_comp_mono e m, ← hk]
  exact imageSubobject_comp_le _ _

end Generic

/-! ## The encoding of a structure of `𝕋_A` -/

section EncodeA

variable {E : Type u} [Category.{v} E] [HasCoproducts.{0} E] (N : Categorical.PreModelA E)

/-- The sorts of a many-sorted structure of `𝕋_A`. -/
def sortObjA : ASort → E
  | .part => N.Part
  | .str => N.Str
  | .re => N.Re

/-- The attributes of a many-sorted structure of `𝕋_A`, with values in their target sort. -/
def attrHomA : (f : AFunc 1) → (sortObjA N .part ⟶ sortObjA N f.target)
  | .pid => N.pid
  | .pname => N.pname
  | .matDesig => N.matDesig
  | .manuf => N.manuf
  | .matDensity => N.matDensity
  | .mass => N.mass

/-- An attribute on a sort of the encoding: the attribute on parts, the identity elsewhere. -/
noncomputable def encFunCompA (f : AFunc 1) : (s : ASort) → (sortObjA N s ⟶ ∐ sortObjA N)
  | .part => attrHomA N f ≫ Sigma.ι (sortObjA N) f.target
  | .str => Sigma.ι (sortObjA N) .str
  | .re => Sigma.ι (sortObjA N) .re

/-- An attribute on the coproduct of the sorts. -/
noncomputable def encFunA (f : AFunc 1) : ∐ sortObjA N ⟶ ∐ sortObjA N :=
  Sigma.desc (encFunCompA N f)

@[reassoc]
theorem ι_encFunA_part (f : AFunc 1) :
    Sigma.ι (sortObjA N) .part ≫ encFunA N f = attrHomA N f ≫ Sigma.ι (sortObjA N) f.target :=
  Sigma.ι_comp_desc _ _

@[reassoc]
theorem ι_encFunA_of_ne (f : AFunc 1) {s : ASort} (hs : s ≠ .part) :
    Sigma.ι (sortObjA N) s ≫ encFunA N f = Sigma.ι (sortObjA N) s := by
  cases s
  · exact absurd rfl hs
  · exact Sigma.ι_comp_desc _ _
  · exact Sigma.ι_comp_desc _ _

variable [HasFiniteLimits E]

/-- The function symbols of the encoding. -/
noncomputable def funMapA :
    {k : ℕ} → AFunc k → ((∏ᶜ fun _ : Fin k => ∐ sortObjA N) ⟶ ∐ sortObjA N)
  | _, .pid => Pi.π _ 0 ≫ encFunA N .pid
  | _, .pname => Pi.π _ 0 ≫ encFunA N .pname
  | _, .matDesig => Pi.π _ 0 ≫ encFunA N .matDesig
  | _, .manuf => Pi.π _ 0 ≫ encFunA N .manuf
  | _, .matDensity => Pi.π _ 0 ≫ encFunA N .matDensity
  | _, .mass => Pi.π _ 0 ≫ encFunA N .mass

/-- The relation symbols of the encoding: the sort predicates are the coproduct injections. -/
noncomputable def relMapA : {k : ℕ} → ARel k → Over (∏ᶜ fun _ : Fin k => ∐ sortObjA N)
  | _, .is s => Over.mk (Sigma.ι (sortObjA N) s ≫ toPowOne _)

/-- **The encoding** of a many-sorted structure of `𝕋_A`: the coproduct of its sorts. -/
noncomputable abbrev encA : CatStructure LA E where
  carrier := ∐ sortObjA N
  funMap := funMapA N
  relMap := relMapA N

theorem encA_funMap (f : AFunc 1) :
    (encA N).funMap (f : LA.Functions 1) = Pi.π _ 0 ≫ encFunA N f := by
  cases f <;> rfl

/-- The attributes of the encoding, on the power `1`. -/
theorem funMapA_one (f : AFunc 1) : funMapA N f = Pi.π _ 0 ≫ encFunA N f := by
  cases f <;> rfl

variable [HasImages E] [FinitaryExtensive E]

/-- The sort predicates of the encoding are the coproduct injections. -/
theorem sortSubA_encA (s : ASort) :
    sortSubA (encA N) s = Subobject.mk (Sigma.ι (sortObjA N) s ≫ toPowOne _) :=
  imageSubobject_mono (Sigma.ι (sortObjA N) s ≫ toPowOne _)

/-- `t` is of sort `s` exactly where it factors through the injection of `s`. -/
theorem factors_interp_isA_encA (s : ASort) {n : ℕ} (t : LA.Term (Fin n)) {Z : E}
    (z : Z ⟶ (encA N).pow n) :
    ((encA N).interp (isA s t)).Factors z ↔
      ∃ w : Z ⟶ sortObjA N s, w ≫ Sigma.ι (sortObjA N) s = z ≫ (encA N).termMap t := by
  rw [interp_isA, sortSubA_encA]
  exact factors_pullback_mk_toPowOne _ _ _

omit [HasImages E] [FinitaryExtensive E] in
/-- An attribute applied to a variable that is a part. -/
theorem comp_termMap_apA_encA (f : AFunc 1) {n : ℕ} (i : Fin n) {Z : E}
    (z : Z ⟶ (encA N).pow n) (w : Z ⟶ sortObjA N .part)
    (hw : w ≫ Sigma.ι (sortObjA N) .part = z ≫ Pi.π _ i) :
    z ≫ (encA N).termMap (apA f (vA i)) = w ≫ attrHomA N f ≫ Sigma.ι (sortObjA N) f.target := by
  rw [termMap_apA, encA_funMap, piLift_comp_π_zero_assoc, ← reassoc_of% hw, ι_encFunA_part]

omit [HasImages E] [FinitaryExtensive E] in
/-- An attribute applied to a variable that is not a part. -/
theorem comp_termMap_apA_encA_of_ne (f : AFunc 1) {s : ASort} (hs : s ≠ .part) {n : ℕ}
    (i : Fin n) {Z : E} (z : Z ⟶ (encA N).pow n) (w : Z ⟶ sortObjA N s)
    (hw : w ≫ Sigma.ι (sortObjA N) s = z ≫ Pi.π _ i) :
    z ≫ (encA N).termMap (apA f (vA i)) = z ≫ Pi.π _ i := by
  rw [termMap_apA, encA_funMap, piLift_comp_π_zero_assoc, ← reassoc_of% hw,
    ι_encFunA_of_ne N f hs, hw]

/-- **The encoding is a model of `𝕋_{A'}`.** -/
theorem isModel_encA_TAPre : (encA N).IsModel TAPre := by
  intro σ hσ
  obtain ⟨a, rfl⟩ := Set.mem_range.1 hσ
  cases a with
  | ty f =>
    change (encA N).interp (isA .part (vA (0 : Fin 1))) ≤
      (encA N).interp (isA f.target (apA f (vA (0 : Fin 1))))
    refine le_of_forall_factors fun z hz => ?_
    obtain ⟨w, hw⟩ := (factors_interp_isA_encA N .part _ z).1 hz
    rw [termMap_vA] at hw
    exact (factors_interp_isA_encA N _ _ z).2
      ⟨w ≫ attrHomA N f, (Category.assoc _ _ _).trans (comp_termMap_apA_encA N f 0 z w hw).symm⟩
  | exh =>
    change (⊤ : Subobject _) ≤ imageSubobject (Sigma.desc fun s : ASort =>
      ((encA N).interp (isA s (vA (0 : Fin 1)))).arrow)
    have hf : ∀ s : ASort, ((encA N).interp (isA s (vA (0 : Fin 1)))).Factors
        (Sigma.ι (sortObjA N) s ≫ toPowOne _) := fun s =>
      (factors_interp_isA_encA N s (vA (0 : Fin 1)) _).2 ⟨𝟙 _, by
        rw [termMap_vA, Category.id_comp, Category.assoc, toPowOne_comp_π, Category.comp_id]⟩
    obtain ⟨k, hk⟩ : ∃ k : (encA N).pow 1 ⟶
        ∐ fun s : ASort => ((encA N).interp (isA s (vA (0 : Fin 1))) : E),
        k ≫ Sigma.desc (fun s : ASort =>
          ((encA N).interp (isA s (vA (0 : Fin 1)))).arrow) = 𝟙 _ :=
      ⟨inv (toPowOne _) ≫ Sigma.desc fun s => Subobject.factorThru _ _ (hf s) ≫
          Sigma.ι (fun s : ASort => ((encA N).interp (isA s (vA (0 : Fin 1))) : E)) s, by
        rw [Category.assoc, IsIso.inv_comp_eq, Category.comp_id]
        refine Sigma.hom_ext _ _ fun s => ?_
        simp⟩
    refine Subobject.le_of_factors ?_
    have := imageSubobject_factors_comp_self (Sigma.desc fun s : ASort =>
      ((encA N).interp (isA s (vA (0 : Fin 1)))).arrow) ((⊤ : Subobject ((encA N).pow 1)).arrow ≫ k)
    rwa [Category.assoc, hk, Category.comp_id] at this
  | disj s t hst =>
    change (encA N).interp (isA s (vA (0 : Fin 1))) ⊓ (encA N).interp (isA t (vA (0 : Fin 1))) ≤
      (encA N).interp GeometricFormula.bot
    obtain ⟨a, ha⟩ := (factors_interp_isA_encA N s (vA (0 : Fin 1)) _).1
      (Subobject.inf_arrow_factors_left ((encA N).interp (isA s (vA (0 : Fin 1))))
        ((encA N).interp (isA t (vA (0 : Fin 1)))))
    obtain ⟨b, hb⟩ := (factors_interp_isA_encA N t (vA (0 : Fin 1)) _).1
      (Subobject.inf_arrow_factors_right ((encA N).interp (isA s (vA (0 : Fin 1))))
        ((encA N).interp (isA t (vA (0 : Fin 1)))))
    exact le_trans (le_bot_of_hom _
      ((FinitaryExtensive.isPullback_initial_to_sigma_ι (sortObjA N) s t hst).lift a b
        (ha.trans hb.symm))) bot_le
  | idt f s hs =>
    change (encA N).interp (isA s (vA (0 : Fin 1))) ≤
      equalizerSubobject ((encA N).termMap (apA f (vA (0 : Fin 1))))
        ((encA N).termMap (vA (0 : Fin 1)))
    refine le_of_forall_factors fun z hz => ?_
    obtain ⟨w, hw⟩ := (factors_interp_isA_encA N s _ z).1 hz
    rw [termMap_vA] at hw
    refine (equalizerSubobject_factors_iff _ _ _).2 ?_
    rw [comp_termMap_apA_encA_of_ne N f hs 0 z w hw, termMap_vA]

/-- **The encoding of a structure satisfying the FD is a model of `𝕋_A`.** -/
theorem isModel_encA (hfd : N.FD) : (encA N).IsModel TA := by
  intro σ hσ
  rcases Set.mem_insert_iff.1 hσ with rfl | hσ
  · change (encA N).interp (isA .part (vA (0 : Fin 2))) ⊓ ((encA N).interp (isA .part (vA 1)) ⊓
        equalizerSubobject ((encA N).termMap (apA .matDesig (vA (0 : Fin 2))))
          ((encA N).termMap (apA .matDesig (vA (1 : Fin 2))))) ≤
      equalizerSubobject ((encA N).termMap (apA .matDensity (vA (0 : Fin 2))))
        ((encA N).termMap (apA .matDensity (vA (1 : Fin 2))))
    refine le_of_forall_factors fun z hz => ?_
    obtain ⟨h0, h'⟩ := (Subobject.inf_factors _).1 hz
    obtain ⟨h1, he⟩ := (Subobject.inf_factors _).1 h'
    obtain ⟨w0, hw0⟩ := (factors_interp_isA_encA N .part _ z).1 h0
    obtain ⟨w1, hw1⟩ := (factors_interp_isA_encA N .part _ z).1 h1
    rw [termMap_vA] at hw0 hw1
    rw [equalizerSubobject_factors_iff] at he ⊢
    rw [comp_termMap_apA_encA N .matDesig 0 z w0 hw0,
      comp_termMap_apA_encA N .matDesig 1 z w1 hw1] at he
    rw [comp_termMap_apA_encA N .matDensity 0 z w0 hw0,
      comp_termMap_apA_encA N .matDensity 1 z w1 hw1]
    have hd : w0 ≫ attrHomA N .matDesig = w1 ≫ attrHomA N .matDesig :=
      (cancel_mono (Sigma.ι (sortObjA N) AFunc.matDesig.target)).1
        ((Category.assoc _ _ _).trans (he.trans (Category.assoc _ _ _).symm))
    have hr : w0 ≫ attrHomA N .matDensity = w1 ≫ attrHomA N .matDensity := hfd w0 w1 hd
    exact (Category.assoc _ _ _).symm.trans ((hr =≫ _).trans (Category.assoc _ _ _))
  · exact isModel_encA_TAPre N σ hσ

end EncodeA

/-! ## The encoding of a structure of `𝕋_B` -/

section EncodeB

variable {E : Type u} [Category.{v} E] [HasCoproducts.{0} E] (N : Categorical.PreModelB E)

/-- The sorts of a many-sorted structure of `𝕋_B`. -/
def sortObjB : BSort → E
  | .part => N.Part
  | .mat => N.Mat
  | .str => N.Str
  | .re => N.Re

/-- The attributes of a many-sorted structure of `𝕋_B`, from their source to their target sort. -/
def attrHomB : (f : BFunc 1) → (sortObjB N f.source ⟶ sortObjB N f.target)
  | .pid => N.pid
  | .pname => N.pname
  | .manuf => N.manuf
  | .partMat => N.partMat
  | .mass => N.mass
  | .desig => N.desig
  | .dens => N.dens

/-- An attribute on a sort of the encoding: the attribute on its source sort, the identity
elsewhere. -/
noncomputable def encFunCompB : (f : BFunc 1) → (s : BSort) → (sortObjB N s ⟶ ∐ sortObjB N)
  | .pid, .part => N.pid ≫ Sigma.ι (sortObjB N) .str
  | .pname, .part => N.pname ≫ Sigma.ι (sortObjB N) .str
  | .manuf, .part => N.manuf ≫ Sigma.ι (sortObjB N) .str
  | .partMat, .part => N.partMat ≫ Sigma.ι (sortObjB N) .mat
  | .mass, .part => N.mass ≫ Sigma.ι (sortObjB N) .re
  | .desig, .mat => N.desig ≫ Sigma.ι (sortObjB N) .str
  | .dens, .mat => N.dens ≫ Sigma.ι (sortObjB N) .re
  | _, s => Sigma.ι (sortObjB N) s

/-- An attribute on the coproduct of the sorts. -/
noncomputable def encFunB (f : BFunc 1) : ∐ sortObjB N ⟶ ∐ sortObjB N :=
  Sigma.desc (encFunCompB N f)

@[reassoc]
theorem ι_encFunB_source (f : BFunc 1) :
    Sigma.ι (sortObjB N) f.source ≫ encFunB N f =
      attrHomB N f ≫ Sigma.ι (sortObjB N) f.target := by
  cases f <;> exact Sigma.ι_comp_desc _ _

@[reassoc]
theorem ι_encFunB_of_ne (f : BFunc 1) {s : BSort} (hs : s ≠ f.source) :
    Sigma.ι (sortObjB N) s ≫ encFunB N f = Sigma.ι (sortObjB N) s := by
  cases f <;> cases s <;> first | exact absurd rfl hs | exact Sigma.ι_comp_desc _ _

variable [HasFiniteLimits E]

/-- The function symbols of the encoding. -/
noncomputable def funMapB :
    {k : ℕ} → BFunc k → ((∏ᶜ fun _ : Fin k => ∐ sortObjB N) ⟶ ∐ sortObjB N)
  | _, .pid => Pi.π _ 0 ≫ encFunB N .pid
  | _, .pname => Pi.π _ 0 ≫ encFunB N .pname
  | _, .manuf => Pi.π _ 0 ≫ encFunB N .manuf
  | _, .partMat => Pi.π _ 0 ≫ encFunB N .partMat
  | _, .mass => Pi.π _ 0 ≫ encFunB N .mass
  | _, .desig => Pi.π _ 0 ≫ encFunB N .desig
  | _, .dens => Pi.π _ 0 ≫ encFunB N .dens

/-- The relation symbols of the encoding: the sort predicates are the coproduct injections. -/
noncomputable def relMapB : {k : ℕ} → BRel k → Over (∏ᶜ fun _ : Fin k => ∐ sortObjB N)
  | _, .is s => Over.mk (Sigma.ι (sortObjB N) s ≫ toPowOne _)

/-- **The encoding** of a many-sorted structure of `𝕋_B`: the coproduct of its sorts. -/
noncomputable abbrev encB : CatStructure LB E where
  carrier := ∐ sortObjB N
  funMap := funMapB N
  relMap := relMapB N

theorem encB_funMap (f : BFunc 1) :
    (encB N).funMap (f : LB.Functions 1) = Pi.π _ 0 ≫ encFunB N f := by
  cases f <;> rfl

/-- The attributes of the encoding, on the power `1`. -/
theorem funMapB_one (f : BFunc 1) : funMapB N f = Pi.π _ 0 ≫ encFunB N f := by
  cases f <;> rfl

variable [HasImages E] [FinitaryExtensive E]

/-- The sort predicates of the encoding are the coproduct injections. -/
theorem sortSubB_encB (s : BSort) :
    sortSubB (encB N) s = Subobject.mk (Sigma.ι (sortObjB N) s ≫ toPowOne _) :=
  imageSubobject_mono (Sigma.ι (sortObjB N) s ≫ toPowOne _)

/-- `t` is of sort `s` exactly where it factors through the injection of `s`. -/
theorem factors_interp_isB_encB (s : BSort) {n : ℕ} (t : LB.Term (Fin n)) {Z : E}
    (z : Z ⟶ (encB N).pow n) :
    ((encB N).interp (isB s t)).Factors z ↔
      ∃ w : Z ⟶ sortObjB N s, w ≫ Sigma.ι (sortObjB N) s = z ≫ (encB N).termMap t := by
  rw [interp_isB, sortSubB_encB]
  exact factors_pullback_mk_toPowOne _ _ _

omit [HasImages E] [FinitaryExtensive E] in
/-- An attribute applied to a variable of its source sort. -/
theorem comp_termMap_apB_encB (f : BFunc 1) {n : ℕ} (i : Fin n) {Z : E}
    (z : Z ⟶ (encB N).pow n) (w : Z ⟶ sortObjB N f.source)
    (hw : w ≫ Sigma.ι (sortObjB N) f.source = z ≫ Pi.π _ i) :
    z ≫ (encB N).termMap (apB f (vB i)) = w ≫ attrHomB N f ≫ Sigma.ι (sortObjB N) f.target := by
  rw [termMap_apB, encB_funMap, piLift_comp_π_zero_assoc, ← reassoc_of% hw, ι_encFunB_source]

omit [HasImages E] [FinitaryExtensive E] in
/-- An attribute applied to a variable outside its source sort. -/
theorem comp_termMap_apB_encB_of_ne (f : BFunc 1) {s : BSort} (hs : s ≠ f.source) {n : ℕ}
    (i : Fin n) {Z : E} (z : Z ⟶ (encB N).pow n) (w : Z ⟶ sortObjB N s)
    (hw : w ≫ Sigma.ι (sortObjB N) s = z ≫ Pi.π _ i) :
    z ≫ (encB N).termMap (apB f (vB i)) = z ≫ Pi.π _ i := by
  rw [termMap_apB, encB_funMap, piLift_comp_π_zero_assoc, ← reassoc_of% hw,
    ι_encFunB_of_ne N f hs, hw]

/-- **The encoding is a model of `𝕋_B`** when `designation` is a monomorphism and `part_mat` a
strong epimorphism. -/
theorem isModel_encB [Mono N.desig] [StrongEpi N.partMat] : (encB N).IsModel TB := by
  intro σ hσ
  obtain ⟨a, rfl⟩ := Set.mem_range.1 hσ
  cases a with
  | ty f =>
    change (encB N).interp (isB f.source (vB (0 : Fin 1))) ≤
      (encB N).interp (isB f.target (apB f (vB (0 : Fin 1))))
    refine le_of_forall_factors fun z hz => ?_
    obtain ⟨w, hw⟩ := (factors_interp_isB_encB N _ _ z).1 hz
    rw [termMap_vB] at hw
    exact (factors_interp_isB_encB N _ _ z).2
      ⟨w ≫ attrHomB N f, (Category.assoc _ _ _).trans (comp_termMap_apB_encB N f 0 z w hw).symm⟩
  | exh =>
    change (⊤ : Subobject _) ≤ imageSubobject (Sigma.desc fun s : BSort =>
      ((encB N).interp (isB s (vB (0 : Fin 1)))).arrow)
    have hf : ∀ s : BSort, ((encB N).interp (isB s (vB (0 : Fin 1)))).Factors
        (Sigma.ι (sortObjB N) s ≫ toPowOne _) := fun s =>
      (factors_interp_isB_encB N s (vB (0 : Fin 1)) _).2 ⟨𝟙 _, by
        rw [termMap_vB, Category.id_comp, Category.assoc, toPowOne_comp_π, Category.comp_id]⟩
    obtain ⟨k, hk⟩ : ∃ k : (encB N).pow 1 ⟶
        ∐ fun s : BSort => ((encB N).interp (isB s (vB (0 : Fin 1))) : E),
        k ≫ Sigma.desc (fun s : BSort =>
          ((encB N).interp (isB s (vB (0 : Fin 1)))).arrow) = 𝟙 _ :=
      ⟨inv (toPowOne _) ≫ Sigma.desc fun s => Subobject.factorThru _ _ (hf s) ≫
          Sigma.ι (fun s : BSort => ((encB N).interp (isB s (vB (0 : Fin 1))) : E)) s, by
        rw [Category.assoc, IsIso.inv_comp_eq, Category.comp_id]
        refine Sigma.hom_ext _ _ fun s => ?_
        simp⟩
    refine Subobject.le_of_factors ?_
    have := imageSubobject_factors_comp_self (Sigma.desc fun s : BSort =>
      ((encB N).interp (isB s (vB (0 : Fin 1)))).arrow) ((⊤ : Subobject ((encB N).pow 1)).arrow ≫ k)
    rwa [Category.assoc, hk, Category.comp_id] at this
  | disj s t hst =>
    change (encB N).interp (isB s (vB (0 : Fin 1))) ⊓ (encB N).interp (isB t (vB (0 : Fin 1))) ≤
      (encB N).interp GeometricFormula.bot
    obtain ⟨a, ha⟩ := (factors_interp_isB_encB N s (vB (0 : Fin 1)) _).1
      (Subobject.inf_arrow_factors_left ((encB N).interp (isB s (vB (0 : Fin 1))))
        ((encB N).interp (isB t (vB (0 : Fin 1)))))
    obtain ⟨b, hb⟩ := (factors_interp_isB_encB N t (vB (0 : Fin 1)) _).1
      (Subobject.inf_arrow_factors_right ((encB N).interp (isB s (vB (0 : Fin 1))))
        ((encB N).interp (isB t (vB (0 : Fin 1)))))
    exact le_trans (le_bot_of_hom _
      ((FinitaryExtensive.isPullback_initial_to_sigma_ι (sortObjB N) s t hst).lift a b
        (ha.trans hb.symm))) bot_le
  | idt f s hs =>
    change (encB N).interp (isB s (vB (0 : Fin 1))) ≤
      equalizerSubobject ((encB N).termMap (apB f (vB (0 : Fin 1))))
        ((encB N).termMap (vB (0 : Fin 1)))
    refine le_of_forall_factors fun z hz => ?_
    obtain ⟨w, hw⟩ := (factors_interp_isB_encB N s _ z).1 hz
    rw [termMap_vB] at hw
    refine (equalizerSubobject_factors_iff _ _ _).2 ?_
    rw [comp_termMap_apB_encB_of_ne N f hs 0 z w hw, termMap_vB]
  | inj =>
    change (encB N).interp (isB .mat (vB (0 : Fin 2))) ⊓ ((encB N).interp (isB .mat (vB 1)) ⊓
        equalizerSubobject ((encB N).termMap (apB .desig (vB (0 : Fin 2))))
          ((encB N).termMap (apB .desig (vB (1 : Fin 2))))) ≤
      equalizerSubobject ((encB N).termMap (vB (0 : Fin 2))) ((encB N).termMap (vB (1 : Fin 2)))
    refine le_of_forall_factors fun z hz => ?_
    obtain ⟨h0, h'⟩ := (Subobject.inf_factors _).1 hz
    obtain ⟨h1, he⟩ := (Subobject.inf_factors _).1 h'
    obtain ⟨w0, hw0⟩ := (factors_interp_isB_encB N .mat _ z).1 h0
    obtain ⟨w1, hw1⟩ := (factors_interp_isB_encB N .mat _ z).1 h1
    rw [termMap_vB] at hw0 hw1
    rw [equalizerSubobject_factors_iff] at he ⊢
    rw [comp_termMap_apB_encB N .desig 0 z w0 hw0,
      comp_termMap_apB_encB N .desig 1 z w1 hw1] at he
    have hd : w0 ≫ attrHomB N .desig = w1 ≫ attrHomB N .desig :=
      (cancel_mono (Sigma.ι (sortObjB N) BFunc.desig.target)).1
        ((Category.assoc _ _ _).trans (he.trans (Category.assoc _ _ _).symm))
    have h01 : w0 = w1 := (cancel_mono N.desig).1 hd
    rw [termMap_vB, termMap_vB, ← hw0, ← hw1, h01]
  | surj =>
    change (encB N).interp (isB .mat (vB (0 : Fin 1))) ≤
      (Subobject.exists (Pi.lift fun i : Fin 1 =>
        Pi.π (fun _ : Fin 2 => (encB N).carrier) i.castSucc)).obj
        ((encB N).interp (isB .part (vB (1 : Fin 2))) ⊓
          equalizerSubobject ((encB N).termMap (apB .partMat (vB (1 : Fin 2))))
            ((encB N).termMap (vB (0 : Fin 2))))
    rw [interp_isB (encB N) .mat (vB (0 : Fin 1)), termMap_vB (encB N) (0 : Fin 1),
      piLift_pi_zero, Subobject.pullback_id, sortSubB_encB N .mat,
      Subobject.exists_eq_imageSubobject]
    obtain ⟨p, hp0, hp1⟩ : ∃ p : N.Part ⟶ (encB N).pow 2,
        p ≫ Pi.π _ 0 = N.partMat ≫ Sigma.ι (sortObjB N) .mat ∧
          p ≫ Pi.π _ 1 = Sigma.ι (sortObjB N) .part :=
      ⟨Pi.lift ![N.partMat ≫ Sigma.ι (sortObjB N) .mat, Sigma.ι (sortObjB N) .part],
        Pi.lift_comp_π _ _, Pi.lift_comp_π _ _⟩
    have hm : Mono (Sigma.ι (sortObjB N) BSort.mat ≫ toPowOne (∐ sortObjB N)) :=
      @mono_comp _ _ _ _ _ _ (mono_sigma_ι (sortObjB N) BSort.mat) _ inferInstance
    refine mk_le_imageSubobject_of_strongEpi N.partMat
      (Sigma.ι (sortObjB N) .mat ≫ toPowOne _) hm _ _ ⟨Subobject.factorThru _ p ?_, ?_⟩
    · refine (Subobject.inf_factors _).2 ⟨(factors_interp_isB_encB N .part _ p).2
        ⟨𝟙 _, by rw [termMap_vB, hp1]; exact Category.id_comp _⟩,
          (equalizerSubobject_factors_iff _ _ _).2 ?_⟩
      rw [comp_termMap_apB_encB N .partMat 1 p (𝟙 _) (by rw [hp1]; exact Category.id_comp _),
        termMap_vB, hp0]
      exact Category.id_comp _
    · have hT : (Sigma.ι (sortObjB N) BSort.mat ≫ toPowOne (∐ sortObjB N)) ≫
          Pi.π (fun _ : Fin 1 => ∐ sortObjB N) 0 = Sigma.ι (sortObjB N) BSort.mat := by
        rw [Category.assoc, toPowOne_comp_π, Category.comp_id]
      rw [Subobject.factorThru_arrow_assoc]
      refine pow_one_ext (Eq.trans ?_
        ((Category.assoc _ _ _).trans (congrArg (N.partMat ≫ ·) hT)).symm)
      simp [hp0]

end EncodeB

end PaviotBridges.Paviot2026.ClassifyingMorita
