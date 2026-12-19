/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import PaviotBridges.Paviot2026.ClassifyingEncode

/-!
# The encodings and decodings are inverse up to isomorphism

The one-sorted encodings `encA`, `encB` of `Paviot2026.ClassifyingEncode` and the decodings
`decodeA`, `decodeB` of `Paviot2026.ClassifyingMorita` are inverse to each other, up to
isomorphism, in a finitary extensive balanced category (every topos of sheaves).

## Main results

* `decodeA_encA`, `decodeB_encB`: decoding the encoding of a many-sorted structure gives it back:
  the sort predicates of the encoding are the coproduct injections;
* `encA_decodeA_isomorphic`, `encB_decodeB_isomorphic`: encoding the decoding of a one-sorted
  model gives it back. The sorts of the model are pairwise disjoint (axiom `disj`) and cover it
  (axiom `exh`), so they present the carrier as their coproduct
  (`PaviotBridges.DisjointCover.isIso_sigmaDesc`); the attributes agree with the encoded ones on
  their source sort by construction, and elsewhere because they are the identity there
  (axiom `idt`).
-/

@[expose] public section

namespace PaviotBridges.Paviot2026.ClassifyingMorita

open CategoryTheory CategoryTheory.Limits LeanPool.ClassifyingTopoi
  PaviotBridges.Paviot2026.Classifying PaviotBridges.DisjointCover

universe v u

/-! ## Generalities -/

section Generic

variable {E : Type u} [Category.{v} E]

/-- Conjugating a commutative square by isomorphisms. -/
theorem inv_comp_eq_comp_inv_of_comm {A B A' B' : E} (e : A ≅ A') (e' : B ≅ B') {f : A ⟶ B}
    {f' : A' ⟶ B'} (h : e.hom ≫ f' = f ≫ e'.hom) : e.inv ≫ f = f' ≫ e'.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact h.symm

/-- `toPowOne` is the inverse of the projection `Pi.π _ 0`. -/
@[reassoc]
theorem π_comp_toPowOne (X : E) [HasProduct fun _ : Fin 1 => X] :
    Pi.π (fun _ : Fin 1 => X) 0 ≫ toPowOne X = 𝟙 _ :=
  pow_one_ext (by simp)

/-- `toPowOne` is natural. -/
@[reassoc]
theorem toPowOne_comp_piMap {X Y : E} [HasProduct fun _ : Fin 1 => X]
    [HasProduct fun _ : Fin 1 => Y] (g : X ⟶ Y) :
    toPowOne X ≫ Limits.Pi.map (fun _ : Fin 1 => g) = g ≫ toPowOne Y :=
  pow_one_ext (by simp)

/-- The isomorphism `X¹ ≅ X`. -/
@[simps]
noncomputable def powOneIso (X : E) [HasProduct fun _ : Fin 1 => X] :
    (∏ᶜ fun _ : Fin 1 => X) ≅ X where
  hom := Pi.π _ 0
  inv := toPowOne X
  hom_inv_id := π_comp_toPowOne X
  inv_hom_id := toPowOne_comp_π X

/-- The image of a morphism out of an empty coproduct is `⊥`. -/
theorem imageSubobject_le_bot_of_isEmpty [HasImages E] [HasInitial E] [InitialMonoClass E]
    {ι : Type*} [IsEmpty ι] {Y : E} (X : ι → E) [HasCoproduct X] (f : ∐ X ⟶ Y) :
    imageSubobject f ≤ ⊥ :=
  imageSubobject_le f (Sigma.desc fun i => isEmptyElim i) (Sigma.hom_ext _ _ fun i => isEmptyElim i)

/-- The false formula is interpreted by `⊥`. -/
theorem interp_bot_le [HasFiniteLimits E] [HasImages E] [HasCoproducts.{0} E] [HasInitial E]
    [InitialMonoClass E] {L : FirstOrder.Language} (M : CatStructure L E) {n : ℕ} :
    M.interp (GeometricFormula.bot : GeometricFormula.{0} L n) ≤ ⊥ := by
  rw [GeometricFormula.bot]
  exact imageSubobject_le_bot_of_isEmpty _ _

/-- A morphism of carriers transports a subobject of `X¹` onto a subobject of `Y¹` in both
directions when it induces an isomorphism between them. -/
theorem le_pullback_piMap_of_iso [HasPullbacks E] {X Y : E} [HasProduct fun _ : Fin 1 => X]
    [HasProduct fun _ : Fin 1 => Y] (e : X ≅ Y) {A : Subobject (∏ᶜ fun _ : Fin 1 => X)}
    {B : Subobject (∏ᶜ fun _ : Fin 1 => Y)} (a : (A : E) ≅ B)
    (w : A.arrow ≫ Limits.Pi.map (fun _ => e.hom) = a.hom ≫ B.arrow) :
    A ≤ (Subobject.pullback (Limits.Pi.map fun _ : Fin 1 => e.hom)).obj B ∧
      B ≤ (Subobject.pullback (Limits.Pi.map fun _ : Fin 1 => e.inv)).obj A := by
  have hm : Limits.Pi.map (fun _ : Fin 1 => e.hom) ≫ Limits.Pi.map (fun _ => e.inv) = 𝟙 _ := by
    ext
    simp
  have w' : B.arrow ≫ Limits.Pi.map (fun _ => e.inv) = a.inv ≫ A.arrow := by
    rw [← Category.id_comp B.arrow, ← a.inv_hom_id]
    simp only [Category.assoc]
    rw [← reassoc_of% w, hm, Category.comp_id]
  refine ⟨le_pullback_of_factors _ _ _ ?_, le_pullback_of_factors _ _ _ ?_⟩
  · rw [w]
    exact Subobject.factors_comp_arrow _
  · rw [w']
    exact Subobject.factors_comp_arrow _

/-- A homomorphism along an isomorphism has the inverse isomorphism as a homomorphism, as far as
the function symbols go. -/
theorem funMap_inv_of_hom {X Y : E} {k : ℕ} [HasProduct fun _ : Fin k => X]
    [HasProduct fun _ : Fin k => Y] (e : X ≅ Y) {F : (∏ᶜ fun _ : Fin k => X) ⟶ X}
    {G : (∏ᶜ fun _ : Fin k => Y) ⟶ Y}
    (w : F ≫ e.hom = Limits.Pi.map (fun _ => e.hom) ≫ G) :
    G ≫ e.inv = Limits.Pi.map (fun _ => e.inv) ≫ F := by
  have hm : Limits.Pi.map (fun _ : Fin k => e.inv) ≫ Limits.Pi.map (fun _ => e.hom) = 𝟙 _ := by
    ext
    simp
  calc G ≫ e.inv
      = (Limits.Pi.map (fun _ : Fin k => e.inv) ≫ Limits.Pi.map (fun _ => e.hom)) ≫
          G ≫ e.inv := by
        rw [hm, Category.id_comp]
    _ = Limits.Pi.map (fun _ : Fin k => e.inv) ≫ (F ≫ e.hom) ≫ e.inv := by
        rw [w]
        simp only [Category.assoc]
    _ = Limits.Pi.map (fun _ : Fin k => e.inv) ≫ F := by simp

/-- An isomorphism of structures of `𝕋_A` from isomorphisms of the sorts commuting with the
attributes. -/
def isoMkA {N N' : Categorical.PreModelA E} (ep : N.Part ≅ N'.Part) (es : N.Str ≅ N'.Str)
    (er : N.Re ≅ N'.Re) (pid : ep.hom ≫ N'.pid = N.pid ≫ es.hom)
    (pname : ep.hom ≫ N'.pname = N.pname ≫ es.hom)
    (matDesig : ep.hom ≫ N'.matDesig = N.matDesig ≫ es.hom)
    (manuf : ep.hom ≫ N'.manuf = N.manuf ≫ es.hom)
    (matDensity : ep.hom ≫ N'.matDensity = N.matDensity ≫ er.hom)
    (mass : ep.hom ≫ N'.mass = N.mass ≫ er.hom) : N ≅ N' where
  hom := Categorical.PreModelA.Hom.mk ep.hom es.hom er.hom pid pname matDesig manuf matDensity mass
  inv := Categorical.PreModelA.Hom.mk ep.inv es.inv er.inv
    (inv_comp_eq_comp_inv_of_comm ep es pid) (inv_comp_eq_comp_inv_of_comm ep es pname)
    (inv_comp_eq_comp_inv_of_comm ep es matDesig) (inv_comp_eq_comp_inv_of_comm ep es manuf)
    (inv_comp_eq_comp_inv_of_comm ep er matDensity) (inv_comp_eq_comp_inv_of_comm ep er mass)
  hom_inv_id := Categorical.PreModelA.Hom.ext ep.hom_inv_id es.hom_inv_id er.hom_inv_id
  inv_hom_id := Categorical.PreModelA.Hom.ext ep.inv_hom_id es.inv_hom_id er.inv_hom_id

/-- The category of structures of `𝕋_B` and their homomorphisms. -/
instance : Category.{v} (Categorical.PreModelB E) where
  Hom := Categorical.PreModelB.Hom
  id := Categorical.PreModelB.Hom.id
  comp := Categorical.PreModelB.Hom.comp
  id_comp _ := Categorical.PreModelB.Hom.ext (Category.id_comp _) (Category.id_comp _)
    (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Categorical.PreModelB.Hom.ext (Category.comp_id _) (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Categorical.PreModelB.Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)
    (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- An isomorphism of structures of `𝕋_B` from isomorphisms of the sorts commuting with the
attributes. -/
def isoMkB {N N' : Categorical.PreModelB E} (ep : N.Part ≅ N'.Part) (em : N.Mat ≅ N'.Mat)
    (es : N.Str ≅ N'.Str) (er : N.Re ≅ N'.Re) (pid : ep.hom ≫ N'.pid = N.pid ≫ es.hom)
    (pname : ep.hom ≫ N'.pname = N.pname ≫ es.hom)
    (manuf : ep.hom ≫ N'.manuf = N.manuf ≫ es.hom)
    (mass : ep.hom ≫ N'.mass = N.mass ≫ er.hom)
    (partMat : ep.hom ≫ N'.partMat = N.partMat ≫ em.hom)
    (desig : em.hom ≫ N'.desig = N.desig ≫ es.hom)
    (dens : em.hom ≫ N'.dens = N.dens ≫ er.hom) : N ≅ N' where
  hom := Categorical.PreModelB.Hom.mk ep.hom em.hom es.hom er.hom pid pname manuf mass partMat
    desig dens
  inv := Categorical.PreModelB.Hom.mk ep.inv em.inv es.inv er.inv
    (inv_comp_eq_comp_inv_of_comm ep es pid) (inv_comp_eq_comp_inv_of_comm ep es pname)
    (inv_comp_eq_comp_inv_of_comm ep es manuf) (inv_comp_eq_comp_inv_of_comm ep er mass)
    (inv_comp_eq_comp_inv_of_comm ep em partMat) (inv_comp_eq_comp_inv_of_comm em es desig)
    (inv_comp_eq_comp_inv_of_comm em er dens)
  hom_inv_id := Categorical.PreModelB.Hom.ext ep.hom_inv_id em.hom_inv_id es.hom_inv_id
    er.hom_inv_id
  inv_hom_id := Categorical.PreModelB.Hom.ext ep.inv_hom_id em.inv_hom_id es.inv_hom_id
    er.inv_hom_id

end Generic

/-! ## Decoding an encoding -/

section DecodeEncA

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] [HasImages E] [HasCoproducts.{0} E]
  [FinitaryExtensive E] (N : Categorical.PreModelA E)

/-- The sort `s` of the encoding of `N` is the sort `s` of `N`. -/
noncomputable def encSortIsoA (s : ASort) : (sortSubA (encA N) s : E) ≅ sortObjA N s :=
  Subobject.isoOfEqMk _ _ (sortSubA_encA N s)

theorem encSortIsoA_hom_comp (s : ASort) :
    (encSortIsoA N s).hom ≫ Sigma.ι (sortObjA N) s ≫ toPowOne _ =
      (sortSubA (encA N) s).arrow :=
  Subobject.ofLEMk_comp _

/-- The attributes of the decoding of the encoding are those of `N`. -/
theorem encSortIsoA_attr (f : AFunc 1) :
    (encSortIsoA N .part).hom ≫ attrHomA N f =
      attrA (encA N) (isModel_encA_TAPre N) f ≫ (encSortIsoA N f.target).hom := by
  rw [← cancel_mono (Sigma.ι (sortObjA N) f.target ≫ toPowOne _)]
  simp only [Category.assoc]
  rw [encSortIsoA_hom_comp]
  refine pow_one_ext ?_
  simp only [Category.assoc, toPowOne_comp_π, Category.comp_id]
  rw [← arrow_funMap (encA N) (isModel_encA_TAPre N) f, ← encSortIsoA_hom_comp N .part]
  simp only [Category.assoc]
  rw [funMapA_one, toPowOne_comp_π_assoc, ι_encFunA_part]

/-- **Decoding the encoding** of a structure of `𝕋_A` gives it back. -/
noncomputable def decodeA_encA : decodeA (encA N) (isModel_encA_TAPre N) ≅ N :=
  isoMkA (encSortIsoA N .part) (encSortIsoA N .str) (encSortIsoA N .re)
    (encSortIsoA_attr N .pid) (encSortIsoA_attr N .pname) (encSortIsoA_attr N .matDesig)
    (encSortIsoA_attr N .manuf) (encSortIsoA_attr N .matDensity) (encSortIsoA_attr N .mass)

end DecodeEncA

section DecodeEncB

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] [HasImages E] [HasCoproducts.{0} E]
  [FinitaryExtensive E] (N : Categorical.PreModelB E)

/-- The sort `s` of the encoding of `N` is the sort `s` of `N`. -/
noncomputable def encSortIsoB (s : BSort) : (sortSubB (encB N) s : E) ≅ sortObjB N s :=
  Subobject.isoOfEqMk _ _ (sortSubB_encB N s)

theorem encSortIsoB_hom_comp (s : BSort) :
    (encSortIsoB N s).hom ≫ Sigma.ι (sortObjB N) s ≫ toPowOne _ =
      (sortSubB (encB N) s).arrow :=
  Subobject.ofLEMk_comp _

variable [Mono N.desig] [StrongEpi N.partMat]

/-- The attributes of the decoding of the encoding are those of `N`. -/
theorem encSortIsoB_attr (f : BFunc 1) :
    (encSortIsoB N f.source).hom ≫ attrHomB N f =
      attrB (encB N) (isModel_encB N) f ≫ (encSortIsoB N f.target).hom := by
  rw [← cancel_mono (Sigma.ι (sortObjB N) f.target ≫ toPowOne _)]
  simp only [Category.assoc]
  rw [encSortIsoB_hom_comp]
  refine pow_one_ext ?_
  simp only [Category.assoc, toPowOne_comp_π, Category.comp_id]
  rw [← arrow_funMapB (encB N) (isModel_encB N) f, ← encSortIsoB_hom_comp N f.source]
  simp only [Category.assoc]
  rw [funMapB_one, toPowOne_comp_π_assoc, ι_encFunB_source]

/-- **Decoding the encoding** of a structure of `𝕋_B` gives it back. -/
noncomputable def decodeB_encB : decodeB (encB N) (isModel_encB N) ≅ N :=
  isoMkB (encSortIsoB N .part) (encSortIsoB N .mat) (encSortIsoB N .str) (encSortIsoB N .re)
    (encSortIsoB_attr N .pid) (encSortIsoB_attr N .pname) (encSortIsoB_attr N .manuf)
    (encSortIsoB_attr N .mass) (encSortIsoB_attr N .partMat) (encSortIsoB_attr N .desig)
    (encSortIsoB_attr N .dens)

end DecodeEncB

/-! ## Encoding a decoding -/

section EncodeDecA

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] [HasImages E] [HasCoproducts.{0} E]
  [FinitaryExtensive E] (M : CatStructure LA E)

omit [FinitaryExtensive E] in
/-- "`x₀` is of sort `s`" is the sort `s`. -/
theorem interp_isA_vA (s : ASort) : M.interp (isA s (vA (0 : Fin 1))) = sortSubA M s := by
  rw [interp_isA, termMap_vA, piLift_pi_zero, Subobject.pullback_id]

/-- The axiom `disj`: the sorts are pairwise disjoint. -/
theorem sortSubA_disjoint (h : M.IsModel TAPre) :
    Pairwise fun s t : ASort => sortSubA M s ⊓ sortSubA M t = ⊥ := by
  intro s t hst
  have hd : M.interp (isA s (vA (0 : Fin 1))) ⊓ M.interp (isA t (vA (0 : Fin 1))) ≤
      M.interp (axA (.disj s t hst)).rhs :=
    h _ (Set.mem_range_self (AAx.disj s t hst))
  rw [interp_isA_vA, interp_isA_vA] at hd
  exact le_bot_iff.1 (hd.trans (interp_bot_le M))

omit [FinitaryExtensive E] in
/-- The axiom `exh`: the sorts cover the carrier. -/
theorem sortSubA_top (h : M.IsModel TAPre) :
    imageSubobject (Sigma.desc fun s : ASort => (sortSubA M s).arrow) = ⊤ := by
  have hx := h _ (Set.mem_range_self AAx.exh)
  change (⊤ : Subobject _) ≤ imageSubobject (Sigma.desc fun s : ASort =>
    (M.interp (isA s (vA (0 : Fin 1)))).arrow) at hx
  have key : ∀ F G : ASort → Subobject (M.pow 1), F = G →
      imageSubobject (Sigma.desc fun s => (F s).arrow) =
        imageSubobject (Sigma.desc fun s => (G s).arrow) := by
    rintro _ _ rfl
    rfl
  exact top_unique (hx.trans (key _ _ (funext (interp_isA_vA M))).le)

omit [FinitaryExtensive E] in
/-- The axiom `idt`: an attribute is the identity outside the sort of parts. -/
theorem arrow_funMap_of_ne (h : M.IsModel TAPre) (f : AFunc 1) {s : ASort} (hs : s ≠ .part) :
    (sortSubA M s).arrow ≫ M.funMap (f : LA.Functions 1) =
      (sortSubA M s).arrow ≫ Pi.π _ 0 := by
  have hi := h _ (Set.mem_range_self (AAx.idt f s hs))
  change M.interp (isA s (vA (0 : Fin 1))) ≤ equalizerSubobject
    (M.termMap (apA f (vA (0 : Fin 1)))) (M.termMap (vA (0 : Fin 1))) at hi
  rw [interp_isA, termMap_vA, piLift_pi_zero, Subobject.pullback_id, termMap_apA, piLift_pi_zero,
    Category.id_comp] at hi
  exact (equalizerSubobject_factors_iff _ _ _).1
    (Subobject.factors_of_le _ hi (Subobject.factors_self _))

variable (h : M.IsModel TAPre)

omit [FinitaryExtensive E] in
/-- The sorts of the decoding are the sort subobjects. -/
noncomputable def decSortIsoA : (s : ASort) → (sortObjA (decodeA M h) s ≅ (sortSubA M s : E))
  | .part => Iso.refl _
  | .str => Iso.refl _
  | .re => Iso.refl _

omit [FinitaryExtensive E] in
@[reassoc]
theorem attrHomA_decSortIsoA (f : AFunc 1) :
    attrHomA (decodeA M h) f ≫ (decSortIsoA M h f.target).hom =
      (decSortIsoA M h .part).hom ≫ attrA M h f := by
  cases f <;> exact (Category.comp_id _).trans (Category.id_comp _).symm

variable [Balanced E]

/-- The carrier of the encoding of the decoding is the carrier: the sorts present it as their
coproduct. -/
noncomputable def recoverIsoA : (encA (decodeA M h)).carrier ≅ M.carrier :=
  Sigma.mapIso (decSortIsoA M h) ≪≫
    @asIso _ _ _ _ (Sigma.desc fun s : ASort => (sortSubA M s).arrow)
      (isIso_sigmaDesc (sortSubA M) (sortSubA_disjoint M h) (sortSubA_top M h)) ≪≫
    powOneIso M.carrier

@[reassoc]
theorem ι_recoverIsoA_hom (s : ASort) :
    Sigma.ι (sortObjA (decodeA M h)) s ≫ (recoverIsoA M h).hom =
      (decSortIsoA M h s).hom ≫ (sortSubA M s).arrow ≫ Pi.π _ 0 := by
  simp [recoverIsoA]

/-- The carrier isomorphism commutes with the attributes. -/
theorem recoverIsoA_funMap (f : AFunc 1) :
    (encA (decodeA M h)).funMap (f : LA.Functions 1) ≫ (recoverIsoA M h).hom =
      Limits.Pi.map (fun _ => (recoverIsoA M h).hom) ≫ M.funMap (f : LA.Functions 1) := by
  rw [encA_funMap]
  refine (cancel_epi (toPowOne _)).1 ?_
  simp only [Category.assoc, toPowOne_comp_π_assoc, toPowOne_comp_piMap_assoc]
  refine Sigma.hom_ext _ _ fun s => ?_
  rw [ι_recoverIsoA_hom_assoc, π_comp_toPowOne_assoc]
  by_cases hs : s = .part
  · subst hs
    rw [ι_encFunA_part_assoc, ι_recoverIsoA_hom, attrHomA_decSortIsoA_assoc,
      ← arrow_funMap M h f]
  · rw [ι_encFunA_of_ne_assoc _ f hs, ι_recoverIsoA_hom, arrow_funMap_of_ne M h f hs]

/-- The carrier isomorphism maps the sorts onto the sorts. -/
theorem recoverIsoA_sort (s : ASort) :
    sortSubA (encA (decodeA M h)) s ≤ (Subobject.pullback
        (Limits.Pi.map fun _ : Fin 1 => (recoverIsoA M h).hom)).obj (sortSubA M s) ∧
      sortSubA M s ≤ (Subobject.pullback
        (Limits.Pi.map fun _ : Fin 1 => (recoverIsoA M h).inv)).obj
          (sortSubA (encA (decodeA M h)) s) :=
  le_pullback_piMap_of_iso (recoverIsoA M h) (encSortIsoA (decodeA M h) s ≪≫ decSortIsoA M h s)
    (by simp only [Iso.trans_hom, Category.assoc, ← encSortIsoA_hom_comp (decodeA M h) s,
      toPowOne_comp_piMap, ι_recoverIsoA_hom_assoc, π_comp_toPowOne, Category.comp_id])

/-- **Encoding the decoding** of a one-sorted model of `𝕋_{A'}` gives it back. -/
theorem encA_decodeA_isomorphic : (encA (decodeA M h)).Isomorphic M := by
  refine ⟨recoverIsoA M h, ⟨fun f => ?_, fun R => ?_⟩, ⟨fun f => ?_, fun R => ?_⟩⟩
  · cases f <;> exact recoverIsoA_funMap M h _
  · cases R with | is s => exact (recoverIsoA_sort M h s).1
  · cases f <;> exact funMap_inv_of_hom _ (recoverIsoA_funMap M h _)
  · cases R with | is s => exact (recoverIsoA_sort M h s).2

end EncodeDecA

section EncodeDecB

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] [HasImages E] [HasCoproducts.{0} E]
  [FinitaryExtensive E] (M : CatStructure LB E)

omit [FinitaryExtensive E] in
/-- "`x₀` is of sort `s`" is the sort `s`. -/
theorem interp_isB_vB (s : BSort) : M.interp (isB s (vB (0 : Fin 1))) = sortSubB M s := by
  rw [interp_isB, termMap_vB, piLift_pi_zero, Subobject.pullback_id]

/-- The axiom `disj`: the sorts are pairwise disjoint. -/
theorem sortSubB_disjoint (h : M.IsModel TB) :
    Pairwise fun s t : BSort => sortSubB M s ⊓ sortSubB M t = ⊥ := by
  intro s t hst
  have hd : M.interp (isB s (vB (0 : Fin 1))) ⊓ M.interp (isB t (vB (0 : Fin 1))) ≤
      M.interp (axB (.disj s t hst)).rhs :=
    h _ (Set.mem_range_self (BAx.disj s t hst))
  rw [interp_isB_vB, interp_isB_vB] at hd
  exact le_bot_iff.1 (hd.trans (interp_bot_le M))

omit [FinitaryExtensive E] in
/-- The axiom `exh`: the sorts cover the carrier. -/
theorem sortSubB_top (h : M.IsModel TB) :
    imageSubobject (Sigma.desc fun s : BSort => (sortSubB M s).arrow) = ⊤ := by
  have hx := h _ (Set.mem_range_self BAx.exh)
  change (⊤ : Subobject _) ≤ imageSubobject (Sigma.desc fun s : BSort =>
    (M.interp (isB s (vB (0 : Fin 1)))).arrow) at hx
  have key : ∀ F G : BSort → Subobject (M.pow 1), F = G →
      imageSubobject (Sigma.desc fun s => (F s).arrow) =
        imageSubobject (Sigma.desc fun s => (G s).arrow) := by
    rintro _ _ rfl
    rfl
  exact top_unique (hx.trans (key _ _ (funext (interp_isB_vB M))).le)

omit [FinitaryExtensive E] in
/-- The axiom `idt`: an attribute is the identity outside its source sort. -/
theorem arrow_funMapB_of_ne (h : M.IsModel TB) (f : BFunc 1) {s : BSort} (hs : s ≠ f.source) :
    (sortSubB M s).arrow ≫ M.funMap (f : LB.Functions 1) =
      (sortSubB M s).arrow ≫ Pi.π _ 0 := by
  have hi := h _ (Set.mem_range_self (BAx.idt f s hs))
  change M.interp (isB s (vB (0 : Fin 1))) ≤ equalizerSubobject
    (M.termMap (apB f (vB (0 : Fin 1)))) (M.termMap (vB (0 : Fin 1))) at hi
  rw [interp_isB, termMap_vB, piLift_pi_zero, Subobject.pullback_id, termMap_apB, piLift_pi_zero,
    Category.id_comp] at hi
  exact (equalizerSubobject_factors_iff _ _ _).1
    (Subobject.factors_of_le _ hi (Subobject.factors_self _))

variable (h : M.IsModel TB)

omit [FinitaryExtensive E] in
/-- The sorts of the decoding are the sort subobjects. -/
noncomputable def decSortIsoB : (s : BSort) → (sortObjB (decodeB M h) s ≅ (sortSubB M s : E))
  | .part => Iso.refl _
  | .mat => Iso.refl _
  | .str => Iso.refl _
  | .re => Iso.refl _

omit [FinitaryExtensive E] in
@[reassoc]
theorem attrHomB_decSortIsoB (f : BFunc 1) :
    attrHomB (decodeB M h) f ≫ (decSortIsoB M h f.target).hom =
      (decSortIsoB M h f.source).hom ≫ attrB M h f := by
  cases f <;> exact (Category.comp_id _).trans (Category.id_comp _).symm

variable [Balanced E]

/-- The carrier of the encoding of the decoding is the carrier: the sorts present it as their
coproduct. -/
noncomputable def recoverIsoB : (encB (decodeB M h)).carrier ≅ M.carrier :=
  Sigma.mapIso (decSortIsoB M h) ≪≫
    @asIso _ _ _ _ (Sigma.desc fun s : BSort => (sortSubB M s).arrow)
      (isIso_sigmaDesc (sortSubB M) (sortSubB_disjoint M h) (sortSubB_top M h)) ≪≫
    powOneIso M.carrier

@[reassoc]
theorem ι_recoverIsoB_hom (s : BSort) :
    Sigma.ι (sortObjB (decodeB M h)) s ≫ (recoverIsoB M h).hom =
      (decSortIsoB M h s).hom ≫ (sortSubB M s).arrow ≫ Pi.π _ 0 := by
  simp [recoverIsoB]

/-- The carrier isomorphism commutes with the attributes. -/
theorem recoverIsoB_funMap (f : BFunc 1) :
    (encB (decodeB M h)).funMap (f : LB.Functions 1) ≫ (recoverIsoB M h).hom =
      Limits.Pi.map (fun _ => (recoverIsoB M h).hom) ≫ M.funMap (f : LB.Functions 1) := by
  rw [encB_funMap]
  refine (cancel_epi (toPowOne _)).1 ?_
  simp only [Category.assoc, toPowOne_comp_π_assoc, toPowOne_comp_piMap_assoc]
  refine Sigma.hom_ext _ _ fun s => ?_
  rw [ι_recoverIsoB_hom_assoc, π_comp_toPowOne_assoc]
  by_cases hs : s = f.source
  · subst hs
    rw [ι_encFunB_source_assoc, ι_recoverIsoB_hom, attrHomB_decSortIsoB_assoc,
      ← arrow_funMapB M h f]
  · rw [ι_encFunB_of_ne_assoc _ f hs, ι_recoverIsoB_hom, arrow_funMapB_of_ne M h f hs]

/-- The carrier isomorphism maps the sorts onto the sorts. -/
theorem recoverIsoB_sort (s : BSort) :
    sortSubB (encB (decodeB M h)) s ≤ (Subobject.pullback
        (Limits.Pi.map fun _ : Fin 1 => (recoverIsoB M h).hom)).obj (sortSubB M s) ∧
      sortSubB M s ≤ (Subobject.pullback
        (Limits.Pi.map fun _ : Fin 1 => (recoverIsoB M h).inv)).obj
          (sortSubB (encB (decodeB M h)) s) :=
  le_pullback_piMap_of_iso (recoverIsoB M h) (encSortIsoB (decodeB M h) s ≪≫ decSortIsoB M h s)
    (by simp only [Iso.trans_hom, Category.assoc, ← encSortIsoB_hom_comp (decodeB M h) s,
      toPowOne_comp_piMap, ι_recoverIsoB_hom_assoc, π_comp_toPowOne, Category.comp_id])

/-- **Encoding the decoding** of a one-sorted model of `𝕋_B` gives it back. -/
theorem encB_decodeB_isomorphic : (encB (decodeB M h)).Isomorphic M := by
  refine ⟨recoverIsoB M h, ⟨fun f => ?_, fun R => ?_⟩, ⟨fun f => ?_, fun R => ?_⟩⟩
  · cases f <;> exact recoverIsoB_funMap M h _
  · cases R with | is s => exact (recoverIsoB_sort M h s).1
  · cases f <;> exact funMap_inv_of_hom _ (recoverIsoB_funMap M h _)
  · cases R with | is s => exact (recoverIsoB_sort M h s).2

end EncodeDecB

end PaviotBridges.Paviot2026.ClassifyingMorita
