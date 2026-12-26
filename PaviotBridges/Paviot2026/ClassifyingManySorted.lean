/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import PaviotBridges.Paviot2026.Classifying
public import LeanPool.ToposTheoreticBridges.ClassifyingTopoi.Examples.Torsors
public import LeanPool.ToposTheoreticBridges.ClassifyingTopoi.ManySortedCat

/-!
# `𝕋_A` and `𝕋_B` as many-sorted geometric theories

The structures of `Paviot2026.Categorical` are the structures, in a category, of the many-sorted
signatures `SA` and `SB` of `Paviot2026.Classifying`, and `𝕋_A`, `𝕋_B` are the one-sorted theories
that lean-pool's `ManySorted.Theory.enc` attaches to many-sorted theories `msTA`, `msTB`. The
encodings and decodings of the next files are those of lean-pool, read through this dictionary.

## Main definitions

* `toMCatA`, `ofMCatA` and `toMCatB`, `ofMCatB`: the functors between the two presentations of the
  many-sorted structures, inverse to each other up to isomorphism (`ofToMCatA`, `toOfMCatA`, …) and
  commuting with the functors that preserve finite products (`toMCatMapA`, `ofMCatMapA`, …);
* `lhomA`, `lhomA'` and `lhomB`, `lhomB'`: the languages `LA` and `LB` are, up to the names of their
  symbols, the languages `SA.language` and `SB.language` of lean-pool's encoding;
* `msTA`, `msTB`: the many-sorted theories, with one axiom (the FD) and two axioms (`designation`
  injective, `part_mat` surjective).

## Main results

* `isModel_typing_iff_TAPre`, `isModel_enc_iff_TA`, `isModel_enc_iff_TB`: a structure of `LA` (of
  `LB`) is a model of `𝕋_{A'}`, `𝕋_A` or `𝕋_B` exactly when it is a model of the typing theory of
  `SA`, of `msTA.enc` or of `msTB.enc`;
* `isModel_msTA_iff`: the models of `msTA` are the structures satisfying the FD;
  `mono_desig_of_isModel_msTB`, `epi_partMat_of_isModel_msTB`, `isModel_msTB`: in the models of
  `msTB`, `designation` is a monomorphism and `part_mat` an epimorphism, and conversely when
  `part_mat` is a strong epimorphism.
-/

@[expose] public section

namespace PaviotBridges.Paviot2026.ClassifyingMorita

open CategoryTheory CategoryTheory.Limits LeanPool.ClassifyingTopoi
  PaviotBridges.Paviot2026.Classifying

universe v v' u u'

instance : Finite ASort :=
  Finite.of_surjective (fun i : Fin 3 => ![ASort.part, .str, .re] i) fun s => by
    cases s
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

instance : Finite BSort :=
  Finite.of_surjective (fun i : Fin 4 => ![BSort.part, .mat, .str, .re] i) fun s => by
    cases s
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

instance : Finite SA.sort := inferInstanceAs (Finite ASort)

instance : Finite SB.sort := inferInstanceAs (Finite BSort)

/-! ## Generalities -/

section Generic

variable {E : Type u} [Category.{v} E]

/-- A morphism into the first power `X¹` is determined by its component. -/
theorem pow_one_ext {X Z : E} [HasProduct fun _ : Fin 1 => X] {f g : Z ⟶ ∏ᶜ fun _ : Fin 1 => X}
    (h : f ≫ Pi.π _ 0 = g ≫ Pi.π _ 0) : f = g := by
  ext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact h

/-- The isomorphism `X ⟶ X¹`. -/
noncomputable abbrev toPowOne (X : E) [HasProduct fun _ : Fin 1 => X] :
    X ⟶ ∏ᶜ fun _ : Fin 1 => X :=
  Pi.lift fun _ => 𝟙 X

instance (X : E) [HasProduct fun _ : Fin 1 => X] : IsIso (toPowOne X) :=
  ⟨⟨Pi.π _ 0, by simp, pow_one_ext (by simp)⟩⟩

/-- `toPowOne` is the inverse of the projection `Pi.π _ 0`. -/
@[reassoc]
theorem π_comp_toPowOne (X : E) [HasProduct fun _ : Fin 1 => X] :
    Pi.π (fun _ : Fin 1 => X) 0 ≫ toPowOne X = 𝟙 _ :=
  pow_one_ext (by simp)

/-- `toPowOne` is natural. -/
@[reassoc]
theorem toPowOne_comp_piMap {X Y : E} [HasProduct fun _ : Fin 1 => X]
    [HasProduct fun _ : Fin 1 => Y] (h : X ⟶ Y) :
    toPowOne X ≫ Limits.Pi.map (fun _ : Fin 1 => h) = h ≫ toPowOne Y :=
  pow_one_ext (by simp)

/-- A functor preserving finite products maps `toPowOne` to `toPowOne`. -/
theorem map_toPowOne {E' : Type u'} [Category.{v'} E'] [HasFiniteProducts E]
    [HasFiniteProducts E'] (F : E ⥤ E') [PreservesFiniteProducts F] (X : E) :
    toPowOne (F.obj X) ≫ inv (piComparison F fun _ : Fin 1 => X) = F.map (toPowOne X) := by
  rw [IsIso.comp_inv_eq]
  refine pow_one_ext ?_
  rw [Category.assoc, piComparison_comp_π, ← F.map_comp]
  simp

/-- An isomorphism of many-sorted structures of a signature without relation symbols, from
isomorphisms of the sorts commuting with the function symbols. -/
def mcatIsoMk {S : ManySorted.Signature.{0}} [∀ n dom, IsEmpty (S.rel n dom)]
    [HasFiniteLimits E] [HasImages E] {M N : ManySorted.MCatStructure S E}
    (e : ∀ s, M.carrier s ≅ N.carrier s)
    (h : ∀ {n : ℕ} {dom : Fin n → S.sort} {cod : S.sort} (f : S.func n dom cod),
      M.funMap f ≫ (e cod).hom = Limits.Pi.map (fun i => (e (dom i)).hom) ≫ N.funMap f) :
    M ≅ N where
  hom := ⟨fun s => (e s).hom, h, fun R => isEmptyElim R⟩
  inv := ⟨fun s => (e s).inv, fun {n dom cod} f => by
      have h1 : Limits.Pi.map (fun i => (e (dom i)).inv) ≫
          Limits.Pi.map (fun i => (e (dom i)).hom) = 𝟙 _ := by
        ext i
        simp
      rw [Iso.comp_inv_eq, Category.assoc, h, ← Category.assoc, h1, Category.id_comp],
    fun R => isEmptyElim R⟩
  hom_inv_id := ManySorted.MCatStructure.Hom.ext (funext fun s => (e s).hom_inv_id)
  inv_hom_id := ManySorted.MCatStructure.Hom.ext (funext fun s => (e s).inv_hom_id)

/-- Two isomorphic models of the typing theory have isomorphic many-sorted structures. -/
theorem nonempty_decodeCat_iso {S : ManySorted.Signature.{0}} [Finite S.sort]
    [HasFiniteLimits E] [HasImages E] [HasCoproducts.{0} E] [FinitaryExtensive E]
    {P Q : CatStructure S.language E} (hP : P.IsModel S.typing) (hQ : Q.IsModel S.typing)
    (h : P.Isomorphic Q) :
    Nonempty (ManySorted.decodeCat hP ≅ ManySorted.decodeCat hQ) :=
  ((ManySorted.isEncoding_decodeCat hP).nonempty_iso_iff
    (ManySorted.isEncoding_decodeCat hQ)).2 h

/-- Isomorphic many-sorted structures have isomorphic encodings. -/
theorem isomorphic_enc {S : ManySorted.Signature.{0}} [Finite S.sort]
    [HasFiniteLimits E] [HasImages E] [HasCoproducts.{0} E] [FinitaryExtensive E]
    {M N : ManySorted.MCatStructure S E} (e : M ≅ N) : M.enc.Isomorphic N.enc :=
  (M.isEncoding_enc.nonempty_iso_iff N.isEncoding_enc).1 ⟨e⟩

/-- The image of a strong epimorphism `e` followed by a monomorphism `m` lies below the image of
`S ⟶ X ⟶ Y` as soon as `e ≫ m` factors through `S`. -/
theorem mk_le_imageSubobject_of_strongEpi [HasImages E] {A B X Y : E} (e : A ⟶ B) [StrongEpi e]
    (m : B ⟶ Y) (_ : Mono m) (S : Subobject X) (g : X ⟶ Y)
    (hS : ∃ k : A ⟶ (S : E), k ≫ S.arrow ≫ g = e ≫ m) :
    Subobject.mk m ≤ imageSubobject (S.arrow ≫ g) := by
  obtain ⟨k, hk⟩ := hS
  rw [← imageSubobject_strongEpi_comp_mono e m, ← hk]
  exact imageSubobject_comp_le _ _

/-- A morphism whose image is everything is an epimorphism. -/
theorem epi_of_top_le_imageSubobject [HasImages E] [HasEqualizers E] {A X : E} (g : A ⟶ X)
    (h : ⊤ ≤ imageSubobject g) : Epi g := by
  have : IsIso (imageSubobject g).arrow :=
    (Subobject.isIso_arrow_iff_eq_top _).2 (top_unique h)
  rw [← imageSubobject_arrow_comp g]
  exact epi_comp _ _

end Generic

/-! ## Isomorphisms of structures -/

section IsoMk

variable {E : Type u} [Category.{v} E]

/-- Conjugating a commutative square by isomorphisms. -/
theorem inv_comp_eq_comp_inv_of_comm {A B A' B' : E} (e : A ≅ A') (e' : B ≅ B') {f : A ⟶ B}
    {f' : A' ⟶ B'} (h : e.hom ≫ f' = f ≫ e'.hom) : e.inv ≫ f = f' ≫ e'.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact h.symm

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

end IsoMk

/-! ## The signature of `𝕋_A` -/

section A

/-- The sorts of a structure of `𝕋_A`. -/
def sortObjA {E : Type u} [Category.{v} E] (N : Categorical.PreModelA E) : ASort → E
  | .part => N.Part
  | .str => N.Str
  | .re => N.Re

/-- The attributes of a structure of `𝕋_A`, from their source to their target sort. -/
def attrHomA {E : Type u} [Category.{v} E] (N : Categorical.PreModelA E) :
    (f : AFunc 1) → (sortObjA N .part ⟶ sortObjA N f.target)
  | .pid => N.pid
  | .pname => N.pname
  | .matDesig => N.matDesig
  | .manuf => N.manuf
  | .matDensity => N.matDensity
  | .mass => N.mass

/-- A homomorphism of structures of `𝕋_A` on each sort. -/
def sortHomA {E : Type u} [Category.{v} E] {N N' : Categorical.PreModelA E} (φ : N ⟶ N') :
    (s : ASort) → (sortObjA N s ⟶ sortObjA N' s)
  | .part => Categorical.PreModelA.Hom.part φ
  | .str => Categorical.PreModelA.Hom.str φ
  | .re => Categorical.PreModelA.Hom.re φ

theorem attrHomA_sortHomA {E : Type u} [Category.{v} E] {N N' : Categorical.PreModelA E}
    (φ : N ⟶ N') (f : AFunc 1) :
    attrHomA N f ≫ sortHomA φ f.target = sortHomA φ .part ≫ attrHomA N' f := by
  cases f with
  | pid => exact (Categorical.PreModelA.Hom.pid φ).symm
  | pname => exact (Categorical.PreModelA.Hom.pname φ).symm
  | matDesig => exact (Categorical.PreModelA.Hom.matDesig φ).symm
  | manuf => exact (Categorical.PreModelA.Hom.manuf φ).symm
  | matDensity => exact (Categorical.PreModelA.Hom.matDensity φ).symm
  | mass => exact (Categorical.PreModelA.Hom.mass φ).symm

instance (n : ℕ) (dom : Fin n → SA.sort) : IsEmpty (SA.rel n dom) :=
  inferInstanceAs (IsEmpty Empty)

section Dictionary

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E]

/-- The interpretation of the function symbols of `SA`. -/
noncomputable def funMapMA (N : Categorical.PreModelA E) :
    {n : ℕ} → {dom : Fin n → ASort} → {cod : ASort} → SAFunc n dom cod →
      ((∏ᶜ fun i => sortObjA N (dom i)) ⟶ sortObjA N cod)
  | _, _, _, .attr f => Pi.π (fun _ : Fin 1 => sortObjA N .part) 0 ≫ attrHomA N f

/-- An attribute of a structure of the signature `SA`, as a morphism between sorts. -/
noncomputable def attrMA (P : ManySorted.MCatStructure SA E) (f : AFunc 1) :
    P.carrier (ASort.part) ⟶ P.carrier (f.target : ASort) :=
  toPowOne (P.carrier (ASort.part)) ≫ P.funMap (SAFunc.attr f)

variable [HasImages E]

/-- The structures of `𝕋_A` as lean-pool's structures of the signature `SA`. -/
noncomputable def toMCatA : Categorical.PreModelA E ⥤ ManySorted.MCatStructure SA E where
  obj N :=
    { carrier := sortObjA N
      funMap := funMapMA N
      relMap := fun R => isEmptyElim R }
  map {N N'} φ :=
    { toHom := sortHomA φ
      map_fun := fun f => by
        cases f with
        | attr f =>
          change (Pi.π (fun _ : Fin 1 => sortObjA N .part) 0 ≫ attrHomA N f) ≫ _ =
            Limits.Pi.map (fun _ : Fin 1 => sortHomA φ .part) ≫ Pi.π _ 0 ≫ attrHomA N' f
          rw [Category.assoc, attrHomA_sortHomA, Limits.Pi.map_π_assoc]
      map_rel := fun R => isEmptyElim R }
  map_id _ := ManySorted.MCatStructure.Hom.ext (funext fun s => by cases s <;> rfl)
  map_comp _ _ := ManySorted.MCatStructure.Hom.ext (funext fun s => by cases s <;> rfl)

/-- The structures of the signature `SA` as structures of `𝕋_A`. -/
noncomputable def ofMCatA : ManySorted.MCatStructure SA E ⥤ Categorical.PreModelA E where
  obj P :=
    { Part := P.carrier ASort.part
      Str := P.carrier ASort.str
      Re := P.carrier ASort.re
      pid := attrMA P .pid
      pname := attrMA P .pname
      matDesig := attrMA P .matDesig
      manuf := attrMA P .manuf
      matDensity := attrMA P .matDensity
      mass := attrMA P .mass }
  map {P Q} φ :=
    have h (f : AFunc 1) : φ.toHom (ASort.part) ≫ attrMA Q f =
        attrMA P f ≫ φ.toHom (f.target : ASort) := by
      have := φ.map_fun (SAFunc.attr f)
      rw [attrMA, attrMA, Category.assoc, this, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ _) (toPowOne_comp_piMap _).symm
    { part := φ.toHom ASort.part
      str := φ.toHom ASort.str
      re := φ.toHom ASort.re
      pid := h .pid
      pname := h .pname
      matDesig := h .matDesig
      manuf := h .manuf
      matDensity := h .matDensity
      mass := h .mass }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The attributes of `toMCatA.obj N` are those of `N`. -/
theorem attrMA_toMCatA (N : Categorical.PreModelA E) (f : AFunc 1) :
    attrMA (toMCatA.obj N) f = attrHomA N f := by
  change toPowOne _ ≫ Pi.π (fun _ : Fin 1 => sortObjA N .part) 0 ≫ attrHomA N f = _
  simp

/-- `ofMCatA` undoes `toMCatA`. -/
noncomputable def ofToMCatA (N : Categorical.PreModelA E) : ofMCatA.obj (toMCatA.obj N) ≅ N :=
  have h := attrMA_toMCatA N
  have h' (f : AFunc 1) := (Category.id_comp (attrHomA N f)).trans
    ((h f).symm.trans (Category.comp_id _).symm)
  isoMkA (Iso.refl _) (Iso.refl _) (Iso.refl _) (h' .pid) (h' .pname) (h' .matDesig) (h' .manuf)
    (h' .matDensity) (h' .mass)

/-- The sorts of `ofMCatA.obj P` are those of `P`. -/
noncomputable def sortIsoMA (P : ManySorted.MCatStructure SA E) :
    (s : ASort) → (sortObjA (ofMCatA.obj P) s ≅ P.carrier s)
  | .part => Iso.refl _
  | .str => Iso.refl _
  | .re => Iso.refl _

/-- `toMCatA` undoes `ofMCatA`. -/
noncomputable def toOfMCatA (P : ManySorted.MCatStructure SA E) :
    toMCatA.obj (ofMCatA.obj P) ≅ P :=
  mcatIsoMk (sortIsoMA P) fun f => by
    cases f with
    | attr f =>
      have h : attrHomA (ofMCatA.obj P) f ≫ (sortIsoMA P f.target).hom =
          (sortIsoMA P .part).hom ≫ attrMA P f := by
        cases f <;> exact (Category.comp_id _).trans (Category.id_comp _).symm
      change (Pi.π (fun _ : Fin 1 => sortObjA (ofMCatA.obj P) .part) 0 ≫
        attrHomA (ofMCatA.obj P) f) ≫ _ =
          Limits.Pi.map (fun _ : Fin 1 => (sortIsoMA P .part).hom) ≫ P.funMap (SAFunc.attr f)
      rw [Category.assoc, h, attrMA, ← toPowOne_comp_piMap_assoc, π_comp_toPowOne_assoc]

section Map

variable {E' : Type u'} [Category.{v'} E'] [HasFiniteLimits E'] [HasImages E'] (F : E ⥤ E')
  [PreservesFiniteProducts F]

/-- `ofMCatA` commutes with the functors preserving finite products. -/
noncomputable def ofMCatMapA (P : ManySorted.MCatStructure SA E) :
    ofMCatA.obj (P.map F) ≅ (ofMCatA.obj P).map F :=
  have h (f : AFunc 1) : attrMA (P.map F) f = F.map (attrMA P f) := by
    change toPowOne (F.obj (P.carrier (ASort.part))) ≫
      inv (piComparison F fun _ : Fin 1 => P.carrier (ASort.part)) ≫
        F.map (P.funMap (SAFunc.attr f)) = F.map (toPowOne _ ≫ P.funMap (SAFunc.attr f))
    rw [← Category.assoc, map_toPowOne, ← F.map_comp]
  have h' (f : AFunc 1) := (Category.id_comp (F.map (attrMA P f))).trans
    ((h f).symm.trans (Category.comp_id _).symm)
  isoMkA (Iso.refl _) (Iso.refl _) (Iso.refl _) (h' .pid) (h' .pname) (h' .matDesig) (h' .manuf)
    (h' .matDensity) (h' .mass)

/-- The sorts of the image are the images of the sorts. -/
def sortMapIsoA (N : Categorical.PreModelA E) :
    (s : ASort) → (F.obj (sortObjA N s) ≅ sortObjA (N.map F) s)
  | .part => Iso.refl _
  | .str => Iso.refl _
  | .re => Iso.refl _

/-- `toMCatA` commutes with the functors preserving finite products. -/
noncomputable def toMCatMapA (N : Categorical.PreModelA E) :
    (toMCatA.obj N).map F ≅ toMCatA.obj (N.map F) :=
  mcatIsoMk (sortMapIsoA F N) fun f => by
    cases f with
    | attr f =>
      have h : F.map (attrHomA N f) ≫ (sortMapIsoA F N f.target).hom =
          (sortMapIsoA F N .part).hom ≫ attrHomA (N.map F) f := by
        cases f <;> exact (Category.comp_id _).trans (Category.id_comp _).symm
      change (inv (piComparison F fun _ : Fin 1 => sortObjA N .part) ≫
        F.map (Pi.π (fun _ : Fin 1 => sortObjA N .part) 0 ≫ attrHomA N f)) ≫ _ =
          Limits.Pi.map (fun _ : Fin 1 => (sortMapIsoA F N .part).hom) ≫
            Pi.π _ 0 ≫ attrHomA (N.map F) f
      rw [Category.assoc, IsIso.inv_comp_eq, F.map_comp, Category.assoc, h,
        Limits.Pi.map_π_assoc, piComparison_comp_π_assoc]

end Map

end Dictionary

/-! ### The languages -/

/-- `LA` in lean-pool's encoding of `SA`. -/
def lhomA : LA →ᴸ SA.language where
  onFunction := fun _ f => funSA f
  onRelation := fun _ R => relSA R

/-- Lean-pool's encoding of `SA` in `LA`. -/
def lhomA' : SA.language →ᴸ LA where
  onFunction := fun _ f => funLA f
  onRelation := fun _ R => relLA R

section Reduct

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E]

theorem reduct_reductA (M : CatStructure LA E) : (M.reduct lhomA').reduct lhomA = M := by
  have hf : ∀ {k : ℕ} (f : AFunc k), funLA (funSA f) = f := fun f => by cases f <;> rfl
  have hr : ∀ {k : ℕ} (R : ARel k), relLA (relSA R) = R := fun R => by cases R; rfl
  obtain ⟨X, a, b⟩ := M
  exact congrArg₂ (CatStructure.mk (L := LA) X)
    (funext fun _ => funext fun f => congrArg a (hf f))
    (funext fun _ => funext fun R => congrArg b (hr R))

theorem reduct_reductA' (P : CatStructure SA.language E) :
    (P.reduct lhomA).reduct lhomA' = P := by
  have hf : ∀ {k : ℕ} (f : ManySorted.EncFunc SA k), funSA (funLA f) = f := fun f => by
    obtain ⟨_, _, f⟩ := f
    cases f with | attr f => cases f <;> rfl
  have hr : ∀ {k : ℕ} (R : ManySorted.EncRel SA k), relSA (relLA R) = R := fun R => by
    cases R with
    | is s => rfl
    | rel dom R => exact isEmptyElim R
  obtain ⟨X, a, b⟩ := P
  exact congrArg₂ (CatStructure.mk (L := SA.language) X)
    (funext fun _ => funext fun f => congrArg a (hf f))
    (funext fun _ => funext fun R => congrArg b (hr R))

end Reduct

/-! ### The theories -/

theorem onTerm_appA (f : AFunc 1) :
    lhomA'.onTerm (ManySorted.app (S := SA) (SAFunc.attr f)) = apA f (vA (0 : Fin 1)) :=
  congrArg (FirstOrder.Language.Term.func (L := LA) f)
    (funext fun i => congrArg FirstOrder.Language.Term.var (Subsingleton.elim i 0))

/-- The FD as a many-sorted sequent, in the context of two parts. -/
def msFD : ManySorted.MSequent SA where
  n := 2
  ctx := fun _ => ASort.part
  lhs := .equal (.func (SAFunc.attr .matDesig) fun _ => .var 0)
    (.func (SAFunc.attr .matDesig) fun _ => .var 1)
  rhs := .equal (.func (SAFunc.attr .matDensity) fun _ => .var 0)
    (.func (SAFunc.attr .matDensity) fun _ => .var 1)

/-- `𝕋_A` as a many-sorted theory: the FD. -/
def msTA : ManySorted.Theory SA := {msFD}

section Models

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] [HasImages E] [HasCoproducts.{0} E]

/-- `𝕋_{A'}` is lean-pool's typing theory of `SA`. -/
theorem isModel_typing_iff_TAPre (M : CatStructure LA E) :
    (M.reduct lhomA').IsModel SA.typing ↔ M.IsModel TAPre := by
  have key (f : AFunc 1) (s : ASort) : M.interp ((ManySorted.isF (S := SA) s
      (ManySorted.app (S := SA) (SAFunc.attr f))).onLHom lhomA') =
        M.interp (isA s (apA f (vA (0 : Fin 1)))) :=
    congrArg (fun t => M.interp (isA s t)) (onTerm_appA f)
  constructor
  · rintro h _ ⟨a, rfl⟩
    cases a with
    | ty f =>
      have h' := h _ ⟨.func _ _ (SAFunc.attr f), rfl⟩
      rw [CatStructure.interp_reduct, CatStructure.interp_reduct] at h'
      exact (le_inf le_rfl le_top).trans (h'.trans (key f f.target).le)
    | exh =>
      have h' := h _ ⟨.exh, rfl⟩
      rw [CatStructure.interp_reduct, CatStructure.interp_reduct] at h'
      exact h'
    | disj s t hst =>
      have h' := h _ ⟨.disj s t hst, rfl⟩
      rw [CatStructure.interp_reduct, CatStructure.interp_reduct] at h'
      refine h'.trans ((ManySorted.imageSubobject_sigmaDesc_le_iff _).2 fun i => ?_)
      exact PEmpty.elim i
    | idt f s hs =>
      have h' := h _ ⟨.junk _ _ (SAFunc.attr f) 0 s hs, rfl⟩
      rw [CatStructure.interp_reduct, CatStructure.interp_reduct] at h'
      exact h'.trans (congrArg (fun t => M.interp (.equal t (vA (0 : Fin 1)))) (onTerm_appA f)).le
  · rintro h _ ⟨a, rfl⟩
    rw [CatStructure.interp_reduct, CatStructure.interp_reduct]
    cases a with
    | exh => exact h _ ⟨.exh, rfl⟩
    | disj s t hst =>
      refine (h _ ⟨.disj s t hst, rfl⟩).trans
        ((ManySorted.imageSubobject_sigmaDesc_le_iff _).2 fun i => ?_)
      exact PEmpty.elim i
    | func dom cod f =>
      cases f with
      | attr f =>
        exact inf_le_left.trans ((h _ ⟨.ty f, rfl⟩).trans (key f f.target).ge)
    | junk dom cod f i s hs =>
      cases f with
      | attr f =>
        obtain rfl := Subsingleton.elim i 0
        exact (h _ ⟨.idt f s hs, rfl⟩).trans
          (congrArg (fun t => M.interp (.equal t (vA (0 : Fin 1)))) (onTerm_appA f)).ge
    | rel dom R => exact isEmptyElim R

/-- `𝕋_A` is lean-pool's one-sorted theory of `msTA`. -/
theorem isModel_enc_iff_TA (M : CatStructure LA E) :
    (M.reduct lhomA').IsModel msTA.enc ↔ M.IsModel TA := by
  have hl : (M.reduct lhomA').interp msFD.enc.lhs = M.interp fdSeq.lhs := by
    rw [CatStructure.interp_reduct]
    exact (inf_assoc _ _ _).trans (congrArg (_ ⊓ ·) (congrArg (· ⊓ _) (inf_top_eq _)))
  have hr : (M.reduct lhomA').interp msFD.enc.rhs = M.interp fdSeq.rhs :=
    CatStructure.interp_reduct _ _ _
  constructor
  · rintro h τ (rfl | hτ)
    · exact hl.ge.trans ((h _ (.inr ⟨msFD, rfl, rfl⟩)).trans hr.le)
    · exact (isModel_typing_iff_TAPre M).1 (fun σ hσ => h σ (.inl hσ)) τ hτ
  · rintro h _ (hτ | ⟨_, rfl, rfl⟩)
    · exact (isModel_typing_iff_TAPre M).2 (fun σ hσ => h σ (TAPre_subset_TA hσ)) _ hτ
    · exact hl.le.trans ((h _ (Set.mem_insert _ _)).trans hr.ge)

/-- **The models of `msTA` are the structures satisfying the FD.** -/
theorem isModel_msTA_iff (P : ManySorted.MCatStructure SA E) :
    P.IsModel msTA ↔ (ofMCatA.obj P).FD := by
  have ht (f : AFunc 1) (i : Fin 2) : P.termMap (σ := fun _ : Fin 2 => ASort.part)
      (.func (SAFunc.attr f) fun _ => .var i) =
        Pi.π (fun _ : Fin 2 => P.carrier ASort.part) i ≫ attrMA P f := by
    change (Pi.lift fun _ : Fin 1 => Pi.π (fun _ : Fin 2 => P.carrier ASort.part) i) ≫
      P.funMap (SAFunc.attr f) = _
    rw [attrMA, ← Category.assoc]
    exact congrArg (· ≫ _) (pow_one_ext (by simp))
  have hi (f : AFunc 1) {Z : E} (z : Z ⟶ ∏ᶜ fun _ : Fin 2 => P.carrier ASort.part) :
      (P.interp (.equal (σ := fun _ : Fin 2 => ASort.part)
        (.func (SAFunc.attr f) fun _ => .var 0)
        (.func (SAFunc.attr f) fun _ => .var 1))).Factors z ↔
          (z ≫ Pi.π _ 0) ≫ attrMA P f = (z ≫ Pi.π _ 1) ≫ attrMA P f := by
    refine (equalizerSubobject_factors_iff _ _ _).trans ?_
    rw [ht, ht, Category.assoc, Category.assoc]
  constructor
  · intro h Z x y hxy
    obtain ⟨z, h0, h1⟩ : ∃ z : Z ⟶ ∏ᶜ fun _ : Fin 2 => P.carrier ASort.part,
        z ≫ Pi.π _ 0 = x ∧ z ≫ Pi.π _ 1 = y :=
      ⟨Pi.lift ![x, y], Pi.lift_comp_π _ _, Pi.lift_comp_π _ _⟩
    have hz (f : AFunc 1) := hi f z
    rw [h0, h1] at hz
    exact (hz .matDensity).1 (Subobject.factors_of_le z (h msFD rfl) ((hz .matDesig).2 hxy))
  · rintro h _ rfl
    refine Subobject.le_of_factors ((hi .matDensity _).2 (h _ _ ?_))
    exact (hi .matDesig _).1 (Subobject.factors_self _)

end Models

end A

/-! ## The signature of `𝕋_B` -/

section B

/-- The sorts of a structure of `𝕋_B`. -/
def sortObjB {E : Type u} [Category.{v} E] (N : Categorical.PreModelB E) : BSort → E
  | .part => N.Part
  | .mat => N.Mat
  | .str => N.Str
  | .re => N.Re

/-- The attributes of a structure of `𝕋_B`, from their source to their target sort. -/
def attrHomB {E : Type u} [Category.{v} E] (N : Categorical.PreModelB E) :
    (f : BFunc 1) → (sortObjB N f.source ⟶ sortObjB N f.target)
  | .pid => N.pid
  | .pname => N.pname
  | .manuf => N.manuf
  | .mass => N.mass
  | .partMat => N.partMat
  | .desig => N.desig
  | .dens => N.dens

/-- A homomorphism of structures of `𝕋_B` on each sort. -/
def sortHomB {E : Type u} [Category.{v} E] {N N' : Categorical.PreModelB E} (φ : N ⟶ N') :
    (s : BSort) → (sortObjB N s ⟶ sortObjB N' s)
  | .part => Categorical.PreModelB.Hom.part φ
  | .mat => Categorical.PreModelB.Hom.mat φ
  | .str => Categorical.PreModelB.Hom.str φ
  | .re => Categorical.PreModelB.Hom.re φ

theorem attrHomB_sortHomB {E : Type u} [Category.{v} E] {N N' : Categorical.PreModelB E}
    (φ : N ⟶ N') (f : BFunc 1) :
    attrHomB N f ≫ sortHomB φ f.target = sortHomB φ f.source ≫ attrHomB N' f := by
  cases f with
  | pid => exact (Categorical.PreModelB.Hom.pid φ).symm
  | pname => exact (Categorical.PreModelB.Hom.pname φ).symm
  | manuf => exact (Categorical.PreModelB.Hom.manuf φ).symm
  | mass => exact (Categorical.PreModelB.Hom.mass φ).symm
  | partMat => exact (Categorical.PreModelB.Hom.partMat φ).symm
  | desig => exact (Categorical.PreModelB.Hom.desig φ).symm
  | dens => exact (Categorical.PreModelB.Hom.dens φ).symm

instance (n : ℕ) (dom : Fin n → SB.sort) : IsEmpty (SB.rel n dom) :=
  inferInstanceAs (IsEmpty Empty)

section Dictionary

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E]

/-- The interpretation of the function symbols of `SB`. -/
noncomputable def funMapMB (N : Categorical.PreModelB E) :
    {n : ℕ} → {dom : Fin n → BSort} → {cod : BSort} → SBFunc n dom cod →
      ((∏ᶜ fun i => sortObjB N (dom i)) ⟶ sortObjB N cod)
  | _, _, _, .attr f => Pi.π (fun _ : Fin 1 => sortObjB N f.source) 0 ≫ attrHomB N f

/-- An attribute of a structure of the signature `SB`, as a morphism between sorts. -/
noncomputable def attrMB (P : ManySorted.MCatStructure SB E) (f : BFunc 1) :
    P.carrier (f.source : BSort) ⟶ P.carrier (f.target : BSort) :=
  toPowOne (P.carrier (f.source : BSort)) ≫ P.funMap (SBFunc.attr f)

variable [HasImages E]

/-- The structures of `𝕋_B` as lean-pool's structures of the signature `SB`. -/
noncomputable def toMCatB : Categorical.PreModelB E ⥤ ManySorted.MCatStructure SB E where
  obj N :=
    { carrier := sortObjB N
      funMap := funMapMB N
      relMap := fun R => isEmptyElim R }
  map {N N'} φ :=
    { toHom := sortHomB φ
      map_fun := fun f => by
        cases f with
        | attr f =>
          change (Pi.π (fun _ : Fin 1 => sortObjB N f.source) 0 ≫ attrHomB N f) ≫ _ =
            Limits.Pi.map (fun _ : Fin 1 => sortHomB φ f.source) ≫ Pi.π _ 0 ≫ attrHomB N' f
          rw [Category.assoc, attrHomB_sortHomB, Limits.Pi.map_π_assoc]
      map_rel := fun R => isEmptyElim R }
  map_id _ := ManySorted.MCatStructure.Hom.ext (funext fun s => by cases s <;> rfl)
  map_comp _ _ := ManySorted.MCatStructure.Hom.ext (funext fun s => by cases s <;> rfl)

/-- The structures of the signature `SB` as structures of `𝕋_B`. -/
noncomputable def ofMCatB : ManySorted.MCatStructure SB E ⥤ Categorical.PreModelB E where
  obj P :=
    { Part := P.carrier BSort.part
      Mat := P.carrier BSort.mat
      Str := P.carrier BSort.str
      Re := P.carrier BSort.re
      pid := attrMB P .pid
      pname := attrMB P .pname
      manuf := attrMB P .manuf
      mass := attrMB P .mass
      partMat := attrMB P .partMat
      desig := attrMB P .desig
      dens := attrMB P .dens }
  map {P Q} φ :=
    have h (f : BFunc 1) : φ.toHom (f.source : BSort) ≫ attrMB Q f =
        attrMB P f ≫ φ.toHom (f.target : BSort) := by
      have := φ.map_fun (SBFunc.attr f)
      rw [attrMB, attrMB, Category.assoc, this, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ _) (toPowOne_comp_piMap _).symm
    { part := φ.toHom BSort.part
      mat := φ.toHom BSort.mat
      str := φ.toHom BSort.str
      re := φ.toHom BSort.re
      pid := h .pid
      pname := h .pname
      manuf := h .manuf
      mass := h .mass
      partMat := h .partMat
      desig := h .desig
      dens := h .dens }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The attributes of `toMCatB.obj N` are those of `N`. -/
theorem attrMB_toMCatB (N : Categorical.PreModelB E) (f : BFunc 1) :
    attrMB (toMCatB.obj N) f = attrHomB N f := by
  change toPowOne _ ≫ Pi.π (fun _ : Fin 1 => sortObjB N f.source) 0 ≫ attrHomB N f = _
  simp

/-- `ofMCatB` undoes `toMCatB`. -/
noncomputable def ofToMCatB (N : Categorical.PreModelB E) : ofMCatB.obj (toMCatB.obj N) ≅ N :=
  have h := attrMB_toMCatB N
  have h' (f : BFunc 1) := (Category.id_comp (attrHomB N f)).trans
    ((h f).symm.trans (Category.comp_id _).symm)
  isoMkB (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) (h' .pid) (h' .pname) (h' .manuf)
    (h' .mass) (h' .partMat) (h' .desig) (h' .dens)

/-- The sorts of `ofMCatB.obj P` are those of `P`. -/
noncomputable def sortIsoMB (P : ManySorted.MCatStructure SB E) :
    (s : BSort) → (sortObjB (ofMCatB.obj P) s ≅ P.carrier s)
  | .part => Iso.refl _
  | .mat => Iso.refl _
  | .str => Iso.refl _
  | .re => Iso.refl _

/-- `toMCatB` undoes `ofMCatB`. -/
noncomputable def toOfMCatB (P : ManySorted.MCatStructure SB E) :
    toMCatB.obj (ofMCatB.obj P) ≅ P :=
  mcatIsoMk (sortIsoMB P) fun f => by
    cases f with
    | attr f =>
      have h : attrHomB (ofMCatB.obj P) f ≫ (sortIsoMB P f.target).hom =
          (sortIsoMB P f.source).hom ≫ attrMB P f := by
        cases f <;> exact (Category.comp_id _).trans (Category.id_comp _).symm
      change (Pi.π (fun _ : Fin 1 => sortObjB (ofMCatB.obj P) f.source) 0 ≫
        attrHomB (ofMCatB.obj P) f) ≫ _ =
          Limits.Pi.map (fun _ : Fin 1 => (sortIsoMB P f.source).hom) ≫ P.funMap (SBFunc.attr f)
      rw [Category.assoc, h, attrMB, ← toPowOne_comp_piMap_assoc, π_comp_toPowOne_assoc]

section Map

variable {E' : Type u'} [Category.{v'} E'] [HasFiniteLimits E'] [HasImages E'] (F : E ⥤ E')
  [PreservesFiniteProducts F]

/-- `ofMCatB` commutes with the functors preserving finite products. -/
noncomputable def ofMCatMapB (P : ManySorted.MCatStructure SB E) :
    ofMCatB.obj (P.map F) ≅ (ofMCatB.obj P).map F :=
  have h (f : BFunc 1) : attrMB (P.map F) f = F.map (attrMB P f) := by
    change toPowOne (F.obj (P.carrier (f.source : BSort))) ≫
      inv (piComparison F fun _ : Fin 1 => P.carrier (f.source : BSort)) ≫
        F.map (P.funMap (SBFunc.attr f)) = F.map (toPowOne _ ≫ P.funMap (SBFunc.attr f))
    rw [← Category.assoc, map_toPowOne, ← F.map_comp]
  have h' (f : BFunc 1) := (Category.id_comp (F.map (attrMB P f))).trans
    ((h f).symm.trans (Category.comp_id _).symm)
  isoMkB (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) (h' .pid) (h' .pname) (h' .manuf)
    (h' .mass) (h' .partMat) (h' .desig) (h' .dens)

/-- The sorts of the image are the images of the sorts. -/
def sortMapIsoB (N : Categorical.PreModelB E) :
    (s : BSort) → (F.obj (sortObjB N s) ≅ sortObjB (N.map F) s)
  | .part => Iso.refl _
  | .mat => Iso.refl _
  | .str => Iso.refl _
  | .re => Iso.refl _

/-- `toMCatB` commutes with the functors preserving finite products. -/
noncomputable def toMCatMapB (N : Categorical.PreModelB E) :
    (toMCatB.obj N).map F ≅ toMCatB.obj (N.map F) :=
  mcatIsoMk (sortMapIsoB F N) fun f => by
    cases f with
    | attr f =>
      have h : F.map (attrHomB N f) ≫ (sortMapIsoB F N f.target).hom =
          (sortMapIsoB F N f.source).hom ≫ attrHomB (N.map F) f := by
        cases f <;> exact (Category.comp_id _).trans (Category.id_comp _).symm
      change (inv (piComparison F fun _ : Fin 1 => sortObjB N f.source) ≫
        F.map (Pi.π (fun _ : Fin 1 => sortObjB N f.source) 0 ≫ attrHomB N f)) ≫ _ =
          Limits.Pi.map (fun _ : Fin 1 => (sortMapIsoB F N f.source).hom) ≫
            Pi.π _ 0 ≫ attrHomB (N.map F) f
      rw [Category.assoc, IsIso.inv_comp_eq, F.map_comp, Category.assoc, h,
        Limits.Pi.map_π_assoc, piComparison_comp_π_assoc]

end Map

end Dictionary

/-! ### The languages -/

/-- `LB` in lean-pool's encoding of `SB`. -/
def lhomB : LB →ᴸ SB.language where
  onFunction := fun _ f => funSB f
  onRelation := fun _ R => relSB R

/-- Lean-pool's encoding of `SB` in `LB`. -/
def lhomB' : SB.language →ᴸ LB where
  onFunction := fun _ f => funLB f
  onRelation := fun _ R => relLB R

section Reduct

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E]

theorem reduct_reductB (M : CatStructure LB E) : (M.reduct lhomB').reduct lhomB = M := by
  have hf : ∀ {k : ℕ} (f : BFunc k), funLB (funSB f) = f := fun f => by cases f <;> rfl
  have hr : ∀ {k : ℕ} (R : BRel k), relLB (relSB R) = R := fun R => by cases R; rfl
  obtain ⟨X, a, b⟩ := M
  exact congrArg₂ (CatStructure.mk (L := LB) X)
    (funext fun _ => funext fun f => congrArg a (hf f))
    (funext fun _ => funext fun R => congrArg b (hr R))

theorem reduct_reductB' (P : CatStructure SB.language E) :
    (P.reduct lhomB).reduct lhomB' = P := by
  have hf : ∀ {k : ℕ} (f : ManySorted.EncFunc SB k), funSB (funLB f) = f := fun f => by
    obtain ⟨_, _, f⟩ := f
    cases f with | attr f => cases f <;> rfl
  have hr : ∀ {k : ℕ} (R : ManySorted.EncRel SB k), relSB (relLB R) = R := fun R => by
    cases R with
    | is s => rfl
    | rel dom R => exact isEmptyElim R
  obtain ⟨X, a, b⟩ := P
  exact congrArg₂ (CatStructure.mk (L := SB.language) X)
    (funext fun _ => funext fun f => congrArg a (hf f))
    (funext fun _ => funext fun R => congrArg b (hr R))

end Reduct

/-! ### The theories -/

theorem onTerm_appB (f : BFunc 1) :
    lhomB'.onTerm (ManySorted.app (S := SB) (SBFunc.attr f)) = apB f (vB (0 : Fin 1)) :=
  congrArg (FirstOrder.Language.Term.func (L := LB) f)
    (funext fun i => congrArg FirstOrder.Language.Term.var (Subsingleton.elim i 0))

/-- "`designation` is injective" as a many-sorted sequent, in the context of two materials. -/
def msInj : ManySorted.MSequent SB where
  n := 2
  ctx := fun _ => BSort.mat
  lhs := .equal (.func (SBFunc.attr .desig) fun _ => .var 0)
    (.func (SBFunc.attr .desig) fun _ => .var 1)
  rhs := .equal (.var 0) (.var 1)

/-- The context of a material and a part. -/
def ctxMatPart : Fin 2 → SB.sort := ![BSort.mat, BSort.part]

/-- "`part_mat` is surjective" as a many-sorted sequent, in the context of a material. -/
def msSurj : ManySorted.MSequent SB where
  n := 1
  ctx := fun i => ctxMatPart i.castSucc
  lhs := .top
  rhs := .ex (.equal (σ := ctxMatPart) (s := BSort.mat)
    (.func (SBFunc.attr .partMat) fun _ => .var 1) (.var 0))

/-- `𝕋_B` as a many-sorted theory: `designation` injective and `part_mat` surjective. -/
def msTB : ManySorted.Theory SB := {msInj, msSurj}

section Models

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] [HasImages E] [HasCoproducts.{0} E]

/-- `𝕋_B` is lean-pool's one-sorted theory of `msTB`. -/
theorem isModel_enc_iff_TB (M : CatStructure LB E) :
    (M.reduct lhomB').IsModel msTB.enc ↔ M.IsModel TB := by
  have key (f : BFunc 1) (s : BSort) : M.interp ((ManySorted.isF (S := SB) s
      (ManySorted.app (S := SB) (SBFunc.attr f))).onLHom lhomB') =
        M.interp (isB s (apB f (vB (0 : Fin 1)))) :=
    congrArg (fun t => M.interp (isB s t)) (onTerm_appB f)
  have hl : (M.reduct lhomB').interp msInj.enc.lhs = M.interp (axB .inj).lhs := by
    rw [CatStructure.interp_reduct]
    exact (inf_assoc _ _ _).trans (congrArg (_ ⊓ ·) (congrArg (· ⊓ _) (inf_top_eq _)))
  have hr : (M.reduct lhomB').interp msInj.enc.rhs = M.interp (axB .inj).rhs :=
    CatStructure.interp_reduct _ _ _
  have hl' : (M.reduct lhomB').interp msSurj.enc.lhs = M.interp (axB .surj).lhs := by
    rw [CatStructure.interp_reduct]
    exact (inf_top_eq _).trans (inf_top_eq _)
  have hr' : (M.reduct lhomB').interp msSurj.enc.rhs = M.interp (axB .surj).rhs :=
    CatStructure.interp_reduct _ _ _
  constructor
  · rintro h _ ⟨a, rfl⟩
    cases a with
    | ty f =>
      have h' := h _ (.inl ⟨.func _ _ (SBFunc.attr f), rfl⟩)
      rw [CatStructure.interp_reduct, CatStructure.interp_reduct] at h'
      exact (le_inf le_rfl le_top).trans (h'.trans (key f f.target).le)
    | exh =>
      have h' := h _ (.inl ⟨.exh, rfl⟩)
      rw [CatStructure.interp_reduct, CatStructure.interp_reduct] at h'
      exact h'
    | disj s t hst =>
      have h' := h _ (.inl ⟨.disj s t hst, rfl⟩)
      rw [CatStructure.interp_reduct, CatStructure.interp_reduct] at h'
      refine h'.trans ((ManySorted.imageSubobject_sigmaDesc_le_iff _).2 fun i => ?_)
      exact PEmpty.elim i
    | idt f s hs =>
      have h' := h _ (.inl ⟨.junk _ _ (SBFunc.attr f) 0 s hs, rfl⟩)
      rw [CatStructure.interp_reduct, CatStructure.interp_reduct] at h'
      exact h'.trans (congrArg (fun t => M.interp (.equal t (vB (0 : Fin 1)))) (onTerm_appB f)).le
    | inj => exact hl.ge.trans ((h _ (.inr ⟨msInj, .inl rfl, rfl⟩)).trans hr.le)
    | surj => exact hl'.ge.trans ((h _ (.inr ⟨msSurj, .inr rfl, rfl⟩)).trans hr'.le)
  · rintro h _ (⟨a, rfl⟩ | ⟨_, rfl | rfl, rfl⟩)
    · rw [CatStructure.interp_reduct, CatStructure.interp_reduct]
      cases a with
      | exh => exact h _ ⟨.exh, rfl⟩
      | disj s t hst =>
        refine (h _ ⟨.disj s t hst, rfl⟩).trans
          ((ManySorted.imageSubobject_sigmaDesc_le_iff _).2 fun i => ?_)
        exact PEmpty.elim i
      | func dom cod f =>
        cases f with
        | attr f =>
          exact inf_le_left.trans ((h _ ⟨.ty f, rfl⟩).trans (key f f.target).ge)
      | junk dom cod f i s hs =>
        cases f with
        | attr f =>
          obtain rfl := Subsingleton.elim i 0
          exact (h _ ⟨.idt f s hs, rfl⟩).trans
            (congrArg (fun t => M.interp (.equal t (vB (0 : Fin 1)))) (onTerm_appB f)).ge
      | rel dom R => exact isEmptyElim R
    · exact hl.le.trans ((h _ ⟨.inj, rfl⟩).trans hr.ge)
    · exact hl'.le.trans ((h _ ⟨.surj, rfl⟩).trans hr'.ge)

omit [HasImages E] [HasCoproducts.{0} E] in
/-- An attribute applied to a term. -/
theorem termMap_attrB (P : ManySorted.MCatStructure SB E) {n : ℕ} {σ : Fin n → SB.sort}
    (f : BFunc 1) (t : ManySorted.Term σ (f.source : BSort)) :
    P.termMap (.func (SBFunc.attr f) fun _ => t) = P.termMap t ≫ attrMB P f := by
  change (Pi.lift fun _ : Fin 1 => P.termMap t) ≫ P.funMap (SBFunc.attr f) = _
  rw [attrMB, ← Category.assoc]
  exact congrArg (· ≫ _) (pow_one_ext (by simp))

/-- The two sides of `msInj`, on generalised elements. -/
theorem msInj_iff (P : ManySorted.MCatStructure SB E) :
    P.interp msInj.lhs ≤ P.interp msInj.rhs ↔ Mono (ofMCatB.obj P).desig := by
  have hl {Z : E} (z : Z ⟶ ∏ᶜ fun _ : Fin 2 => P.carrier BSort.mat) :
      (P.interp msInj.lhs).Factors z ↔
        (z ≫ Pi.π _ 0) ≫ attrMB P .desig = (z ≫ Pi.π _ 1) ≫ attrMB P .desig := by
    refine (equalizerSubobject_factors_iff _ _ _).trans (iff_of_eq (congrArg₂ _ ?_ ?_))
    · exact (congrArg (z ≫ ·) (termMap_attrB (σ := fun _ : Fin 2 => BSort.mat) P .desig
        (.var 0))).trans (Category.assoc _ _ _).symm
    · exact (congrArg (z ≫ ·) (termMap_attrB (σ := fun _ : Fin 2 => BSort.mat) P .desig
        (.var 1))).trans (Category.assoc _ _ _).symm
  have hr {Z : E} (z : Z ⟶ ∏ᶜ fun _ : Fin 2 => P.carrier BSort.mat) :
      (P.interp msInj.rhs).Factors z ↔ z ≫ Pi.π _ 0 = z ≫ Pi.π _ 1 :=
    equalizerSubobject_factors_iff _ _ _
  constructor
  · intro h
    refine ⟨fun {Z} (x y : Z ⟶ P.carrier BSort.mat) hxy => ?_⟩
    obtain ⟨z, h0, h1⟩ : ∃ z : Z ⟶ ∏ᶜ fun _ : Fin 2 => P.carrier BSort.mat,
        z ≫ Pi.π _ 0 = x ∧ z ≫ Pi.π _ 1 = y :=
      ⟨Pi.lift ![x, y], Pi.lift_comp_π _ _, Pi.lift_comp_π _ _⟩
    have h' := (hr z).1 (Subobject.factors_of_le z h ((hl z).2 (by rw [h0, h1]; exact hxy)))
    rwa [h0, h1] at h'
  · intro h
    refine Subobject.le_of_factors ((hr _).2 (h.right_cancellation _ _ ?_))
    exact (hl _).1 (Subobject.factors_self _)

/-- In a model of `msTB`, `designation` is a monomorphism. -/
theorem mono_desig_of_isModel_msTB {P : ManySorted.MCatStructure SB E} (h : P.IsModel msTB) :
    Mono (ofMCatB.obj P).desig :=
  (msInj_iff P).1 (h msInj (.inl rfl))

/-- The pairs `(m, p)` with `part_mat p = m`. -/
noncomputable def graphPartMat (P : ManySorted.MCatStructure SB E) : Subobject (P.ctx ctxMatPart) :=
  P.interp (.equal (σ := ctxMatPart) (s := BSort.mat)
    (.func (SBFunc.attr .partMat) fun _ => .var 1) (.var 0))

theorem graphPartMat_factors_iff (P : ManySorted.MCatStructure SB E) {Z : E}
    (z : Z ⟶ P.ctx ctxMatPart) :
    (graphPartMat P).Factors z ↔ (z ≫ Pi.π (fun i => P.carrier (ctxMatPart i)) 1) ≫
      attrMB P .partMat = z ≫ Pi.π (fun i => P.carrier (ctxMatPart i)) 0 := by
  refine (equalizerSubobject_factors_iff _ _ _).trans (iff_of_eq (congrArg₂ _ ?_ rfl))
  exact (congrArg (z ≫ ·) (termMap_attrB (σ := ctxMatPart) P .partMat (.var 1))).trans
    (Category.assoc _ _ _).symm

theorem interp_msSurj_rhs (P : ManySorted.MCatStructure SB E) :
    P.interp msSurj.rhs = imageSubobject ((graphPartMat P).arrow ≫ P.init ctxMatPart) :=
  Subobject.exists_eq_imageSubobject _ _

/-- The projection to the material, in the context of a material. -/
noncomputable abbrev ctxMatπ (P : ManySorted.MCatStructure SB E) :
    (P.ctx fun i : Fin 1 => ctxMatPart i.castSucc) ⟶ P.carrier BSort.mat :=
  Pi.π (fun i : Fin 1 => P.carrier (ctxMatPart i.castSucc)) 0

/-- A material, as an assignment of the context of a material. -/
noncomputable def toCtxMat (P : ManySorted.MCatStructure SB E) :
    P.carrier BSort.mat ⟶ P.ctx fun i : Fin 1 => ctxMatPart i.castSucc :=
  Pi.lift fun i => match i with
    | 0 => 𝟙 _

omit [HasImages E] [HasCoproducts.{0} E] in
theorem toCtxMat_comp_π (P : ManySorted.MCatStructure SB E) : toCtxMat P ≫ ctxMatπ P = 𝟙 _ :=
  Pi.lift_comp_π _ _

omit [HasImages E] [HasCoproducts.{0} E] in
theorem π_comp_toCtxMat (P : ManySorted.MCatStructure SB E) : ctxMatπ P ≫ toCtxMat P = 𝟙 _ := by
  refine Limits.Pi.hom_ext _ _ fun j => ?_
  obtain rfl := Subsingleton.elim j 0
  exact (Category.assoc _ _ _).trans ((congrArg (ctxMatπ P ≫ ·) (toCtxMat_comp_π P)).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm))

instance isIso_toCtxMat (P : ManySorted.MCatStructure SB E) : IsIso (toCtxMat P) :=
  ⟨⟨ctxMatπ P, toCtxMat_comp_π P, π_comp_toCtxMat P⟩⟩

instance isIso_ctxMatπ (P : ManySorted.MCatStructure SB E) : IsIso (ctxMatπ P) :=
  ⟨⟨toCtxMat P, π_comp_toCtxMat P, toCtxMat_comp_π P⟩⟩

/-- In a model of `msTB`, `part_mat` is an epimorphism: the existential is read as an image. -/
theorem epi_partMat_of_isModel_msTB {P : ManySorted.MCatStructure SB E} (h : P.IsModel msTB) :
    Epi (ofMCatB.obj P).partMat := by
  have hle := h msSurj (.inr rfl)
  rw [interp_msSurj_rhs] at hle
  have h1 : Epi ((graphPartMat P).arrow ≫ P.init ctxMatPart) :=
    epi_of_top_le_imageSubobject _ hle
  have hπ : Epi (ctxMatπ P) := @IsIso.epi_of_iso _ _ _ _ _ (isIso_ctxMatπ P)
  have he : ((graphPartMat P).arrow ≫ P.init ctxMatPart) ≫ ctxMatπ P =
      ((graphPartMat P).arrow ≫ Pi.π (fun i => P.carrier (ctxMatPart i)) 1) ≫
        attrMB P .partMat := by
    rw [(graphPartMat_factors_iff P _).1 (Subobject.factors_self _), Category.assoc]
    exact congrArg (_ ≫ ·) (Pi.lift_comp_π _ _)
  have h2 : Epi (((graphPartMat P).arrow ≫ P.init ctxMatPart) ≫ ctxMatπ P) :=
    @epi_comp _ _ _ _ _ _ h1 _ hπ
  rw [he] at h2
  exact @epi_of_epi _ _ _ _ _ _ (attrMB P .partMat) h2

/-- A structure whose `designation` is a monomorphism and whose `part_mat` is a strong epimorphism
is a model of `msTB`. -/
theorem isModel_msTB {P : ManySorted.MCatStructure SB E} (h₁ : Mono (ofMCatB.obj P).desig)
    (h₂ : StrongEpi (ofMCatB.obj P).partMat) : P.IsModel msTB := by
  rintro _ (rfl | rfl)
  · exact (msInj_iff P).2 h₁
  · rw [interp_msSurj_rhs]
    have hm : Mono (toCtxMat P) := @IsIso.mono_of_iso _ _ _ _ _ (isIso_toCtxMat P)
    have hπ : Mono (ctxMatπ P) := @IsIso.mono_of_iso _ _ _ _ _ (isIso_ctxMatπ P)
    let p : P.carrier BSort.part ⟶ P.carrier BSort.mat := attrMB P .partMat
    have hp : StrongEpi p := h₂
    let z : P.carrier BSort.part ⟶ P.ctx ctxMatPart :=
      Pi.lift fun i => match i with
        | 0 => p
        | 1 => 𝟙 _
    have hz0 : z ≫ Pi.π (fun i => P.carrier (ctxMatPart i)) 0 = p := Pi.lift_comp_π _ _
    have hz1 : z ≫ Pi.π (fun i => P.carrier (ctxMatPart i)) 1 = 𝟙 _ := Pi.lift_comp_π _ _
    have hz : (graphPartMat P).Factors z := by
      rw [graphPartMat_factors_iff, hz0, hz1]
      exact Category.id_comp _
    have hle := mk_le_imageSubobject_of_strongEpi p (toCtxMat P) hm
      (graphPartMat P) (P.init ctxMatPart) ⟨Subobject.factorThru _ z hz, by
        rw [Subobject.factorThru_arrow_assoc, ← cancel_mono (ctxMatπ P), Category.assoc,
          Category.assoc, toCtxMat_comp_π, Category.comp_id]
        exact (congrArg (z ≫ ·) (Pi.lift_comp_π _ _)).trans hz0⟩
    exact ((Subobject.isIso_iff_mk_eq_top _).1 (isIso_toCtxMat P)).ge.trans hle

end Models

end B

end PaviotBridges.Paviot2026.ClassifyingMorita
