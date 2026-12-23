/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import PaviotBridges.Paviot2026.PartMaterial
public import PaviotBridges.Paviot2026.Categorical
public import LeanPool.ToposTheoreticBridges.ClassifyingTopoi.ManySorted
public import LeanPool.ToposTheoreticBridges.ClassifyingTopoi.TypeSemantics
public import LeanPool.ToposTheoreticBridges.ClassifyingTopoi.Quotients
public import LeanPool.ToposTheoreticBridges.ClassifyingTopoi.Bridges
public import LeanPool.ToposTheoreticBridges.ClassifyingTopoi.Unconditional
public import LeanPool.ToposTheoreticBridges.SheafRegular

/-!
# The theories of Section 5 as geometric theories, and their classifying topoi

The theories `𝕋_{A'}`, `𝕋_A` and `𝕋_B` of Paviot–Fortineau–Lamouri (arXiv:2612.25357v1,
Section 5) are many-sorted. The geometric logic of lean-pool
(`LeanPool.ClassifyingTopoi`, over Mathlib's one-sorted `FirstOrder.Language`) is one-sorted, so
each theory is encoded in the usual way: one unary relation symbol per sort, the attributes as
unary function symbols, and axioms saying that every element has exactly one sort
(`exh`, `disj`), that each attribute maps its source sort into its target sort (`ty`) and that it is
the identity outside its source sort (`idt`). The attributes are total on the carrier; `idt` fixes
their value outside the source sort, so that a one-sorted model carries no data beyond its
many-sorted structure (without it, the values outside the source sort would be free extra data,
which the many-sorted models do not have).

## Main definitions

* `LA`, `TAPre`, `TA`: the language of `𝕋_A`, the theory `𝕋_{A'}` (typing axioms only) and
  `𝕋_A = 𝕋_{A'} + FD`;
* `LB`, `TB`: the language and the theory of `𝕋_B` (typing, `designation` injective, `part_mat`
  surjective);
* `SA`, `SB`: the many-sorted signatures, in the sense of lean-pool's `ManySorted`;
* `EncA`, `EncB`: the one-sorted structure of a many-sorted structure (the disjoint union of its
  sorts), lean-pool's `ManySorted.Structure.Enc`; `decA`, `decModelA`, `decB`, `decModelB`: the
  many-sorted structure of a model, lean-pool's `ManySorted.decode`.

The typing axioms of `TAPre` and `TB` are those of lean-pool's `ManySorted.Signature.typing`, in the
languages `LA` and `LB`, whose symbols are kept as plain enumerations: the categorical encoding of
`Paviot2026.ClassifyingEncode` is by cases on them.

## Main results

Set-models (goal 1):
* `isSetModel_encA_iff`: the encoding of a structure of the signature of `𝕋_A` is a set-model of
  `TA` iff the structure satisfies the FD; `isSetModel_encA`, `isSetModel_encB` for `TAPre` and
  `TB`;
* `decModelA`, `decModelB`: every set-model of `TA` (of `TB`) gives a `ModelA` (a `ModelB`);
* `isModel_ofStructure_encA_iff`, `isModel_ofStructure_encB`: the same in the categorical
  semantics of lean-pool in the topos `Type`.

Classifying topoi (goals 2 and 3):
* `moritaEquivalent_TA_TB_iff`: `𝕋_A` and `𝕋_B` have classifying sites, and their Morita
  equivalence (Proposition 5.1 at the level of topoi) is the equivalence of the two topoi of
  sheaves; `exists_orderIso_quotients_of_moritaEquivalent`: what it gives, the bridge between
  their quotients (unconditional in `Paviot2026.ClassifyingUnconditional`);
* `nonempty_equivalence_sheaf` (Proposition 5.1 in every sheaf topos): for every small site
  `(C, J)`, flattening is an equivalence between the categories of many-sorted models of `𝕋_B`
  and of `𝕋_A` in `Sh(C, J)` (`Paviot2026.Categorical`, through lean-pool's `regular_sheaf`);
  `exists_iso_flatten_iff_sheaf`, `fd_of_restoring_sheaf`: the restoring axiom and its minimality
  in `Sh(C, J)`;
* `fd_largestSubtopos` (§4.5, §5.2.4): on a classifying site `(C, J, U)` of `𝕋_{A'}`, the topology
  `quotientTopology U TA` classifies `𝕋_A`, and it is the smallest topology `J₁ ≥ J` for which the
  sheafified generic model satisfies the FD: `Sh(C, quotientTopology U TA)` is the largest subtopos
  of the classifying topos of `𝕋_{A'}` in which the FD holds; every inverse image that sends the
  generic model to a model of `𝕋_A` factors through it.

## The Morita equivalence

Proposition 5.1 holds in every sheaf topos for the many-sorted models of `Paviot2026.Categorical`
(`nonempty_equivalence_sheaf`). By `moritaEquivalent_TA_TB_iff` the Morita equivalence
`MoritaEquivalent TA TB` amounts to an equivalence between the two topoi of sheaves. It is proved
downstream, in `Paviot2026.ClassifyingUnconditional` (`moritaEquivalent_TA_TB`), through the
reduction of `Paviot2026.ClassifyingMorita` to translations between one-sorted structures that are
natural in the topos and inverse to each other on models.
-/

@[expose] public section

namespace PaviotBridges.Paviot2026.Classifying

open CategoryTheory CategoryTheory.Limits LeanPool.ClassifyingTopoi

attribute [local instance high] Sheaf.instHasColimitsOfShape

/-! ## The language and the theories of `𝕋_A` -/

/-- The sorts of `𝕋_A`. -/
inductive ASort
  /-- Parts. -/
  | part
  /-- Strings. -/
  | str
  /-- Reals. -/
  | re

/-- The relation symbols of the one-sorted encoding of `𝕋_A`: one unary predicate per sort. -/
inductive ARel : ℕ → Type
  /-- Being of sort `s`. -/
  | is (s : ASort) : ARel 1

/-- The function symbols of `𝕋_A`: the six attributes of a part. -/
inductive AFunc : ℕ → Type
  /-- The part identifier. -/
  | pid : AFunc 1
  /-- The part name. -/
  | pname : AFunc 1
  /-- The material designation. -/
  | matDesig : AFunc 1
  /-- The manufacturer. -/
  | manuf : AFunc 1
  /-- The material density. -/
  | matDensity : AFunc 1
  /-- The mass. -/
  | mass : AFunc 1

/-- The sort of the value of an attribute of `𝕋_A`. -/
def AFunc.target : AFunc 1 → ASort
  | .pid => .str
  | .pname => .str
  | .matDesig => .str
  | .manuf => .str
  | .matDensity => .re
  | .mass => .re

/-- The one-sorted language of `𝕋_A`. -/
def LA : FirstOrder.Language := ⟨AFunc, ARel⟩

/-- The `i`-th variable of the context `Fin n`, a term of `LA`. -/
def vA {n : ℕ} (i : Fin n) : LA.Term (Fin n) := .var i

/-- An attribute applied to a term of `LA`. -/
def apA {n : ℕ} (f : AFunc 1) (t : LA.Term (Fin n)) : LA.Term (Fin n) :=
  .func (f : LA.Functions 1) fun _ => t

/-- The atomic formula "`t` is of sort `s`". -/
def isA {n : ℕ} (s : ASort) (t : LA.Term (Fin n)) : GeometricFormula.{0} LA n :=
  .rel (ARel.is s : LA.Relations 1) fun _ => t

/-- The axioms of `𝕋_{A'}`. -/
inductive AAx
  /-- An attribute maps parts to its target sort. -/
  | ty (f : AFunc 1)
  /-- Every element has a sort. -/
  | exh
  /-- No element has two different sorts. -/
  | disj (s t : ASort) (h : s ≠ t)
  /-- An attribute is the identity outside the sort of parts. -/
  | idt (f : AFunc 1) (s : ASort) (h : s ≠ .part)

/-- The sequents of the axioms of `𝕋_{A'}`. -/
def axA : AAx → Sequent.{0} LA
  | .ty f => ⟨1, isA .part (vA 0), isA f.target (apA f (vA 0))⟩
  | .exh => ⟨1, .top, .iSup fun s : ASort => isA s (vA 0)⟩
  | .disj s t _ => ⟨1, .and (isA s (vA 0)) (isA t (vA 0)), .bot⟩
  | .idt f s _ => ⟨1, isA s (vA 0), .equal (apA f (vA 0)) (vA 0)⟩

/-- The functional dependency `mat_desig(p₁) = mat_desig(p₂) ⊢ mat_density(p₁) = mat_density(p₂)`,
for parts `p₁, p₂`. -/
def fdSeq : Sequent.{0} LA :=
  ⟨2, .and (isA .part (vA 0)) (.and (isA .part (vA 1))
      (.equal (apA .matDesig (vA 0)) (apA .matDesig (vA 1)))),
    .equal (apA .matDensity (vA 0)) (apA .matDensity (vA 1))⟩

/-- The theory `𝕋_{A'}`: the signature of `𝕋_A` with its typing axioms and no FD. -/
def TAPre : GeometricTheory.{0} LA := Set.range axA

/-- The theory `𝕋_A = 𝕋_{A'} + FD`. -/
def TA : GeometricTheory.{0} LA := insert fdSeq TAPre

/-- `𝕋_A` is a quotient of `𝕋_{A'}`. -/
theorem TAPre_subset_TA : TAPre ⊆ TA := Set.subset_insert _ _

/-! ## The many-sorted signature of `𝕋_A`, and the encoding of its structures -/

/-- The function symbols of the many-sorted signature of `𝕋_A`: the attributes, with their
sorts. -/
inductive SAFunc : (n : ℕ) → (Fin n → ASort) → ASort → Type
  /-- An attribute, from its sort of parts to its target sort. -/
  | attr (f : AFunc 1) : SAFunc 1 (fun _ => .part) f.target

/-- The many-sorted signature of `𝕋_A` (lean-pool, `ManySorted.Signature`): no relation symbol. -/
def SA : ManySorted.Signature.{0} where
  sort := ASort
  func := SAFunc
  rel _ _ := Empty

/-- The sorts of a structure of the signature of `𝕋_A`. -/
def carrierA (N : PreModelA) : ASort → Type
  | .part => N.Part
  | .str => N.Str
  | .re => N.Re

/-- The attributes of a structure of the signature of `𝕋_A`. -/
def attrFunA (N : PreModelA) : (f : AFunc 1) → carrierA N ASort.part → carrierA N f.target
  | .pid => N.pid
  | .pname => N.pname
  | .matDesig => N.matDesig
  | .manuf => N.manuf
  | .matDensity => N.matDensity
  | .mass => N.mass

/-- The interpretation of the function symbols of `SA`. -/
def funMapSA (N : PreModelA) : {n : ℕ} → {dom : Fin n → ASort} → {cod : ASort} →
    SAFunc n dom cod → ((i : Fin n) → carrierA N (dom i)) → carrierA N cod
  | _, _, _, .attr f, y => attrFunA N f (y 0)

/-- A structure of the signature of `𝕋_A` as a many-sorted structure of lean-pool. -/
def structA (N : PreModelA) : ManySorted.Structure.{0, 0} SA where
  carrier := carrierA N
  funMap := funMapSA N
  relMap := fun R _ => Empty.elim R

/-- The structure of the signature of `𝕋_A` of a many-sorted structure of lean-pool. -/
def ofStructA (P : ManySorted.Structure.{0, 0} SA) : PreModelA where
  Part := P.carrier ASort.part
  Str := P.carrier ASort.str
  Re := P.carrier ASort.re
  pid p := P.funMap (SAFunc.attr .pid) fun _ => p
  pname p := P.funMap (SAFunc.attr .pname) fun _ => p
  matDesig p := P.funMap (SAFunc.attr .matDesig) fun _ => p
  manuf p := P.funMap (SAFunc.attr .manuf) fun _ => p
  matDensity p := P.funMap (SAFunc.attr .matDensity) fun _ => p
  mass p := P.funMap (SAFunc.attr .mass) fun _ => p

/-- An attribute as a function symbol of lean-pool's encoding of `SA`. -/
def symA (f : AFunc 1) : ManySorted.EncFunc SA 1 :=
  .mk (S := SA) (fun _ => ASort.part) f.target (SAFunc.attr f)

/-- The function symbols of `LA`, in lean-pool's encoding of `SA`. -/
def funSA : {n : ℕ} → AFunc n → ManySorted.EncFunc SA n
  | _, .pid => symA .pid
  | _, .pname => symA .pname
  | _, .matDesig => symA .matDesig
  | _, .manuf => symA .manuf
  | _, .matDensity => symA .matDensity
  | _, .mass => symA .mass

/-- The relation symbols of `LA`, in lean-pool's encoding of `SA`. -/
def relSA : {n : ℕ} → ARel n → ManySorted.EncRel SA n
  | _, .is s => .is (S := SA) s

/-- The one-sorted carrier of a structure of the signature of `𝕋_A`: the disjoint union of its
sorts (lean-pool, `ManySorted.Structure.Enc`). -/
abbrev EncA (N : PreModelA) : Type := (structA N).Enc

/-- The encoding as an `LA`-structure: lean-pool's, read through `funSA` and `relSA`. -/
noncomputable instance (N : PreModelA) : LA.Structure (EncA N) where
  funMap f x := (structA N).encFunMap (funSA f) x
  RelMap r x := (structA N).encRelMap (relSA r) x

/-- An attribute applied to an element of a structure of `LA`. -/
def appA {M : Type} [LA.Structure M] (f : AFunc 1) (x : M) : M :=
  FirstOrder.Language.Structure.funMap (L := LA) f fun _ : Fin 1 => x

theorem appA_eq (N : PreModelA) (f : AFunc 1) (a : EncA N) :
    appA f a = (structA N).encFunMap (symA f) fun _ => a := by
  cases f <;> rfl

/-- The attributes of the encoding are those of the structure. -/
theorem appA_encA (N : PreModelA) (f : AFunc 1) (p : carrierA N ASort.part) :
    appA f (⟨ASort.part, p⟩ : EncA N) = ⟨f.target, attrFunA N f p⟩ :=
  (appA_eq N f _).trans
    (ManySorted.Structure.encFunMap_mk (M := structA N) (SAFunc.attr f) fun _ => p)

/-- The encoding of a structure of the signature of `𝕋_A` is a set-model of `𝕋_{A'}`. -/
theorem isSetModel_encA (N : PreModelA) : TAPre.IsSetModel (EncA N) := by
  have h := ManySorted.isSetModel_enc (structA N)
  intro σ hσ
  obtain ⟨a, rfl⟩ := Set.mem_range.1 hσ
  cases a with
  | ty f =>
    intro (x : Fin 1 → EncA N) (hx : (x 0).1 = ASort.part)
    have h' := ManySorted.hasSort_mapF h (SAFunc.attr f) (fun _ => x 0) fun _ => hx
    exact (congrArg Sigma.fst (appA_eq N f (x 0))).trans h'
  | exh => exact fun (x : Fin 1 → EncA N) _ => ⟨(x 0).1, rfl⟩
  | disj s t hst =>
    exact fun (x : Fin 1 → EncA N) (hx : (x 0).1 = s ∧ (x 0).1 = t) =>
      (hst (hx.1.symm.trans hx.2)).elim
  | idt f s hs =>
    exact fun (x : Fin 1 → EncA N) (hx : (x 0).1 = s) =>
      (appA_eq N f (x 0)).trans (ManySorted.Structure.encFunMap_junk (M := structA N)
        (SAFunc.attr f) (fun _ => x 0) 0 fun h' => hs (hx.symm.trans h'))

/-- The encoding of a structure of the signature of `𝕋_A` is a set-model of `𝕋_A` iff the
structure satisfies the FD. -/
theorem isSetModel_encA_iff (N : PreModelA) : TA.IsSetModel (EncA N) ↔ N.FD := by
  have e₁ := appA_encA N .matDesig
  have e₂ := appA_encA N .matDensity
  constructor
  · intro h p q hpq
    have h' : appA .matDensity (⟨ASort.part, p⟩ : EncA N) = appA .matDensity ⟨ASort.part, q⟩ :=
      h fdSeq (Set.mem_insert _ _) ![(⟨ASort.part, p⟩ : EncA N), ⟨ASort.part, q⟩]
        (And.intro rfl (And.intro rfl ((e₁ p).trans
          ((congrArg (fun s => (⟨ASort.str, s⟩ : EncA N)) hpq).trans (e₁ q).symm))))
    exact eq_of_heq (Sigma.mk.inj ((e₂ p).symm.trans (h'.trans (e₂ q)))).2
  · intro hfd σ hσ
    rcases Set.mem_insert_iff.1 hσ with rfl | hσ
    · have key : ∀ a b : EncA N, a.1 = ASort.part ∧ b.1 = ASort.part ∧
          appA .matDesig a = appA .matDesig b → appA .matDensity a = appA .matDensity b := by
        rintro ⟨s, p⟩ ⟨t, q⟩ ⟨hs, ht, hpq⟩
        obtain rfl : s = ASort.part := hs
        obtain rfl : t = ASort.part := ht
        have hd := hfd p q (eq_of_heq (Sigma.mk.inj ((e₁ p).symm.trans (hpq.trans (e₁ q)))).2)
        exact (e₂ p).trans
          ((congrArg (fun r => (⟨ASort.re, r⟩ : EncA N)) hd).trans (e₂ q).symm)
      exact fun (x : Fin 2 → EncA N) hx => key (x 0) (x 1) hx
    · exact isSetModel_encA N σ hσ

/-- In the categorical semantics of lean-pool, in the topos `Type`: the encoding of a structure
of the signature of `𝕋_A` is a model of `𝕋_A` iff the structure satisfies the FD. -/
theorem isModel_ofStructure_encA_iff (N : PreModelA) :
    (CatStructure.ofStructure (L := LA) (EncA N)).IsModel TA ↔ N.FD :=
  (CatStructure.isModel_ofStructure_iff TA (EncA N)).trans (isSetModel_encA_iff N)

/-! ## The many-sorted structure of a set-model of `𝕋_A` -/

section DecodeA

variable {M : Type} [LA.Structure M]

/-- The function symbols of lean-pool's encoding of `SA`, in `LA`. -/
def funLA : {n : ℕ} → ManySorted.EncFunc SA n → AFunc n
  | _, .mk _ _ (SAFunc.attr f) => f

/-- The relation symbols of lean-pool's encoding of `SA`, in `LA`. -/
def relLA : {n : ℕ} → ManySorted.EncRel SA n → ARel n
  | _, .is s => .is s
  | _, .rel _ R => Empty.elim R

/-- A structure of `LA` as a structure of lean-pool's encoding of `SA`. -/
@[reducible]
def encStructA (M : Type) [LA.Structure M] : SA.language.Structure M where
  funMap f x := FirstOrder.Language.Structure.funMap (L := LA) (funLA f) x
  RelMap r x := FirstOrder.Language.Structure.RelMap (L := LA) (relLA r) x

attribute [local instance] encStructA

/-- A set-model of `𝕋_{A'}` is a set-model of lean-pool's typing theory of `SA`. -/
theorem isSetModel_typingA (h : TAPre.IsSetModel M) : SA.typing.IsSetModel M := by
  have hc (x : Fin 1 → M) : ∃ a, x = fun _ => a :=
    ⟨x 0, funext fun i => congrArg x (Subsingleton.elim i 0)⟩
  rintro _ ⟨a, rfl⟩
  cases a with
  | exh =>
    intro (x : Fin 1 → M) _
    obtain ⟨s, hs⟩ := h _ (Set.mem_range_self (f := axA) AAx.exh) x trivial
    exact ⟨s, hs⟩
  | disj s t hst =>
    exact fun (x : Fin 1 → M) hx => (GeometricFormula.realize_bot _
      (h _ (Set.mem_range_self (f := axA) (AAx.disj s t hst)) x (And.intro hx.1 hx.2))).elim
  | func dom cod f =>
    cases f with
    | attr g =>
      intro (x : Fin 1 → M) hx
      have hx := (ManySorted.realize_typed (S := SA) (fun _ : Fin 1 => ASort.part) x).1 hx 0
      obtain ⟨a, rfl⟩ := hc x
      exact h _ (Set.mem_range_self (f := axA) (AAx.ty g)) (fun _ => a) hx
  | junk dom cod f i s hs =>
    cases f with
    | attr g =>
      intro (x : Fin 1 → M) hx
      obtain ⟨a, rfl⟩ := hc x
      exact h _ (Set.mem_range_self (f := axA) (AAx.idt g s hs)) (fun _ => a) hx
  | rel dom R => exact Empty.elim R

/-- The many-sorted structure of a set-model of `𝕋_{A'}` (lean-pool, `ManySorted.decode`): each sort
is the subtype of the elements of that sort. -/
def decA (h : TAPre.IsSetModel M) : PreModelA :=
  ofStructA (ManySorted.decode (isSetModel_typingA h))

/-- A set-model of `𝕋_A` is a set-model of `𝕋_{A'}`. -/
theorem isSetModel_TAPre (h : TA.IsSetModel M) : TAPre.IsSetModel M :=
  fun σ hσ => h σ (TAPre_subset_TA hσ)

/-- The model of `𝕋_A` (in the sense of `PartMaterial`) of a set-model of `𝕋_A`. -/
def decModelA (h : TA.IsSetModel M) : ModelA where
  toPreModelA := decA (isSetModel_TAPre h)
  fd := fun (p q : {x : M // ManySorted.HasSort (S := SA) ASort.part x}) hpq =>
    Subtype.ext (h fdSeq (Set.mem_insert _ _) ![p.1, q.1]
      (And.intro p.2 (And.intro q.2 (congrArg Subtype.val hpq))))

end DecodeA

/-! ## The language and the theory of `𝕋_B` -/

/-- The sorts of `𝕋_B`. -/
inductive BSort
  /-- Parts. -/
  | part
  /-- Materials. -/
  | mat
  /-- Strings. -/
  | str
  /-- Reals. -/
  | re

/-- The relation symbols of the one-sorted encoding of `𝕋_B`: one unary predicate per sort. -/
inductive BRel : ℕ → Type
  /-- Being of sort `s`. -/
  | is (s : BSort) : BRel 1

/-- The function symbols of `𝕋_B`. -/
inductive BFunc : ℕ → Type
  /-- The part identifier. -/
  | pid : BFunc 1
  /-- The part name. -/
  | pname : BFunc 1
  /-- The manufacturer. -/
  | manuf : BFunc 1
  /-- The material of a part. -/
  | partMat : BFunc 1
  /-- The mass. -/
  | mass : BFunc 1
  /-- The designation of a material. -/
  | desig : BFunc 1
  /-- The density of a material. -/
  | dens : BFunc 1

/-- The sort of the argument of an attribute of `𝕋_B`. -/
def BFunc.source : BFunc 1 → BSort
  | .desig => .mat
  | .dens => .mat
  | _ => .part

/-- The sort of the value of an attribute of `𝕋_B`. -/
def BFunc.target : BFunc 1 → BSort
  | .pid => .str
  | .pname => .str
  | .manuf => .str
  | .partMat => .mat
  | .mass => .re
  | .desig => .str
  | .dens => .re

/-- The one-sorted language of `𝕋_B`. -/
def LB : FirstOrder.Language := ⟨BFunc, BRel⟩

/-- The `i`-th variable of the context `Fin n`, a term of `LB`. -/
def vB {n : ℕ} (i : Fin n) : LB.Term (Fin n) := .var i

/-- An attribute applied to a term of `LB`. -/
def apB {n : ℕ} (f : BFunc 1) (t : LB.Term (Fin n)) : LB.Term (Fin n) :=
  .func (f : LB.Functions 1) fun _ => t

/-- The atomic formula "`t` is of sort `s`". -/
def isB {n : ℕ} (s : BSort) (t : LB.Term (Fin n)) : GeometricFormula.{0} LB n :=
  .rel (BRel.is s : LB.Relations 1) fun _ => t

/-- The axioms of `𝕋_B`. -/
inductive BAx
  /-- An attribute maps its source sort to its target sort. -/
  | ty (f : BFunc 1)
  /-- Every element has a sort. -/
  | exh
  /-- No element has two different sorts. -/
  | disj (s t : BSort) (h : s ≠ t)
  /-- An attribute is the identity outside its source sort. -/
  | idt (f : BFunc 1) (s : BSort) (h : s ≠ f.source)
  /-- `designation` is injective. -/
  | inj
  /-- `part_mat` is surjective. -/
  | surj

/-- The sequents of the axioms of `𝕋_B`. -/
def axB : BAx → Sequent.{0} LB
  | .ty f => ⟨1, isB f.source (vB 0), isB f.target (apB f (vB 0))⟩
  | .exh => ⟨1, .top, .iSup fun s : BSort => isB s (vB 0)⟩
  | .disj s t _ => ⟨1, .and (isB s (vB 0)) (isB t (vB 0)), .bot⟩
  | .idt f s _ => ⟨1, isB s (vB 0), .equal (apB f (vB 0)) (vB 0)⟩
  | .inj => ⟨2, .and (isB .mat (vB 0)) (.and (isB .mat (vB 1))
      (.equal (apB .desig (vB 0)) (apB .desig (vB 1)))), .equal (vB 0) (vB 1)⟩
  | .surj => ⟨1, isB .mat (vB 0),
      .ex (.and (isB .part (vB 1)) (.equal (apB .partMat (vB 1)) (vB 0)))⟩

/-- The theory `𝕋_B`. -/
def TB : GeometricTheory.{0} LB := Set.range axB

/-! ## The many-sorted signature of `𝕋_B`, and the encoding of its structures -/

/-- The function symbols of the many-sorted signature of `𝕋_B`: the attributes, with their
sorts. -/
inductive SBFunc : (n : ℕ) → (Fin n → BSort) → BSort → Type
  /-- An attribute, from its source sort to its target sort. -/
  | attr (f : BFunc 1) : SBFunc 1 (fun _ => f.source) f.target

/-- The many-sorted signature of `𝕋_B` (lean-pool, `ManySorted.Signature`): no relation symbol. -/
def SB : ManySorted.Signature.{0} where
  sort := BSort
  func := SBFunc
  rel _ _ := Empty

/-- The sorts of a structure of the signature of `𝕋_B`. -/
def carrierB (N : PreModelB) : BSort → Type
  | .part => N.Part
  | .mat => N.Mat
  | .str => N.Str
  | .re => N.Re

/-- The attributes of a structure of the signature of `𝕋_B`. -/
def attrFunB (N : PreModelB) : (f : BFunc 1) → carrierB N f.source → carrierB N f.target
  | .pid => N.pid
  | .pname => N.pname
  | .manuf => N.manuf
  | .partMat => N.partMat
  | .mass => N.mass
  | .desig => N.desig
  | .dens => N.dens

/-- The interpretation of the function symbols of `SB`. -/
def funMapSB (N : PreModelB) : {n : ℕ} → {dom : Fin n → BSort} → {cod : BSort} →
    SBFunc n dom cod → ((i : Fin n) → carrierB N (dom i)) → carrierB N cod
  | _, _, _, .attr f, y => attrFunB N f (y 0)

/-- A structure of the signature of `𝕋_B` as a many-sorted structure of lean-pool. -/
def structB (N : PreModelB) : ManySorted.Structure.{0, 0} SB where
  carrier := carrierB N
  funMap := funMapSB N
  relMap := fun R _ => Empty.elim R

/-- The structure of the signature of `𝕋_B` of a many-sorted structure of lean-pool. -/
def ofStructB (P : ManySorted.Structure.{0, 0} SB) : PreModelB where
  Part := P.carrier BSort.part
  Mat := P.carrier BSort.mat
  Str := P.carrier BSort.str
  Re := P.carrier BSort.re
  pid p := P.funMap (SBFunc.attr .pid) fun _ => p
  pname p := P.funMap (SBFunc.attr .pname) fun _ => p
  manuf p := P.funMap (SBFunc.attr .manuf) fun _ => p
  partMat p := P.funMap (SBFunc.attr .partMat) fun _ => p
  mass p := P.funMap (SBFunc.attr .mass) fun _ => p
  desig p := P.funMap (SBFunc.attr .desig) fun _ => p
  dens p := P.funMap (SBFunc.attr .dens) fun _ => p

/-- An attribute as a function symbol of lean-pool's encoding of `SB`. -/
def symB (f : BFunc 1) : ManySorted.EncFunc SB 1 :=
  .mk (S := SB) (fun _ => f.source) f.target (SBFunc.attr f)

/-- The function symbols of `LB`, in lean-pool's encoding of `SB`. -/
def funSB : {n : ℕ} → BFunc n → ManySorted.EncFunc SB n
  | _, .pid => symB .pid
  | _, .pname => symB .pname
  | _, .manuf => symB .manuf
  | _, .partMat => symB .partMat
  | _, .mass => symB .mass
  | _, .desig => symB .desig
  | _, .dens => symB .dens

/-- The relation symbols of `LB`, in lean-pool's encoding of `SB`. -/
def relSB : {n : ℕ} → BRel n → ManySorted.EncRel SB n
  | _, .is s => .is (S := SB) s

/-- The one-sorted carrier of a structure of the signature of `𝕋_B`: the disjoint union of its
sorts (lean-pool, `ManySorted.Structure.Enc`). -/
abbrev EncB (N : PreModelB) : Type := (structB N).Enc

/-- The encoding as an `LB`-structure: lean-pool's, read through `funSB` and `relSB`. -/
noncomputable instance (N : PreModelB) : LB.Structure (EncB N) where
  funMap f x := (structB N).encFunMap (funSB f) x
  RelMap r x := (structB N).encRelMap (relSB r) x

/-- An attribute applied to an element of a structure of `LB`. -/
def appB {M : Type} [LB.Structure M] (f : BFunc 1) (x : M) : M :=
  FirstOrder.Language.Structure.funMap (L := LB) f fun _ : Fin 1 => x

theorem appB_eq (N : PreModelB) (f : BFunc 1) (a : EncB N) :
    appB f a = (structB N).encFunMap (symB f) fun _ => a := by
  cases f <;> rfl

/-- The attributes of the encoding are those of the structure. -/
theorem appB_encB (N : PreModelB) (f : BFunc 1) (p : carrierB N f.source) :
    appB f (⟨f.source, p⟩ : EncB N) = ⟨f.target, attrFunB N f p⟩ :=
  (appB_eq N f _).trans
    (ManySorted.Structure.encFunMap_mk (M := structB N) (SBFunc.attr f) fun _ => p)

/-- The encoding of a model of `𝕋_B` (in the sense of `PartMaterial`) is a set-model of the
encoded `𝕋_B`. -/
theorem isSetModel_encB (M : ModelB) : TB.IsSetModel (EncB M.toPreModelB) := by
  have h := ManySorted.isSetModel_enc (structB M.toPreModelB)
  intro σ hσ
  obtain ⟨a, rfl⟩ := Set.mem_range.1 hσ
  cases a with
  | ty f =>
    intro (x : Fin 1 → EncB M.toPreModelB) (hx : (x 0).1 = f.source)
    have h' := ManySorted.hasSort_mapF h (SBFunc.attr f) (fun _ => x 0) fun _ => hx
    exact (congrArg Sigma.fst (appB_eq M.toPreModelB f (x 0))).trans h'
  | exh => exact fun (x : Fin 1 → EncB M.toPreModelB) _ => ⟨(x 0).1, rfl⟩
  | disj s t hst =>
    exact fun (x : Fin 1 → EncB M.toPreModelB) (hx : (x 0).1 = s ∧ (x 0).1 = t) =>
      (hst (hx.1.symm.trans hx.2)).elim
  | idt f s hs =>
    exact fun (x : Fin 1 → EncB M.toPreModelB) (hx : (x 0).1 = s) =>
      (appB_eq M.toPreModelB f (x 0)).trans (ManySorted.Structure.encFunMap_junk
        (M := structB M.toPreModelB) (SBFunc.attr f) (fun _ => x 0) 0
        fun h' => hs (hx.symm.trans h'))
  | inj =>
    have e := appB_encB M.toPreModelB .desig
    have key : ∀ a b : EncB M.toPreModelB, a.1 = BSort.mat ∧ b.1 = BSort.mat ∧
        appB .desig a = appB .desig b → a = b := by
      rintro ⟨s, m⟩ ⟨t, m'⟩ ⟨hs, ht, hm⟩
      obtain rfl : s = BSort.mat := hs
      obtain rfl : t = BSort.mat := ht
      exact congrArg (fun r => (⟨BSort.mat, r⟩ : EncB M.toPreModelB))
        (M.inj (eq_of_heq (Sigma.mk.inj ((e m).symm.trans (hm.trans (e m')))).2))
    exact fun (x : Fin 2 → EncB M.toPreModelB) hx => key (x 0) (x 1) hx
  | surj =>
    have key : ∀ a : EncB M.toPreModelB, a.1 = BSort.mat →
        ∃ b : EncB M.toPreModelB, b.1 = BSort.part ∧ appB .partMat b = a := by
      rintro ⟨s, m⟩ hs
      obtain rfl : s = BSort.mat := hs
      obtain ⟨p, hp⟩ := M.surj m
      exact ⟨⟨BSort.part, p⟩, rfl, (appB_encB M.toPreModelB .partMat p).trans
        (congrArg (fun r => (⟨BSort.mat, r⟩ : EncB M.toPreModelB)) hp)⟩
    exact fun (x : Fin 1 → EncB M.toPreModelB) hx => key (x 0) hx

/-- The same in the categorical semantics of lean-pool, in the topos `Type`. -/
theorem isModel_ofStructure_encB (M : ModelB) :
    (CatStructure.ofStructure (L := LB) (EncB M.toPreModelB)).IsModel TB :=
  (CatStructure.isModel_ofStructure_iff TB _).2 (isSetModel_encB M)

/-! ## The many-sorted structure of a set-model of `𝕋_B` -/

section DecodeB

variable {M : Type} [LB.Structure M]

/-- The function symbols of lean-pool's encoding of `SB`, in `LB`. -/
def funLB : {n : ℕ} → ManySorted.EncFunc SB n → BFunc n
  | _, .mk _ _ (SBFunc.attr f) => f

/-- The relation symbols of lean-pool's encoding of `SB`, in `LB`. -/
def relLB : {n : ℕ} → ManySorted.EncRel SB n → BRel n
  | _, .is s => .is s
  | _, .rel _ R => Empty.elim R

/-- A structure of `LB` as a structure of lean-pool's encoding of `SB`. -/
@[reducible]
def encStructB (M : Type) [LB.Structure M] : SB.language.Structure M where
  funMap f x := FirstOrder.Language.Structure.funMap (L := LB) (funLB f) x
  RelMap r x := FirstOrder.Language.Structure.RelMap (L := LB) (relLB r) x

attribute [local instance] encStructB

/-- A set-model of `𝕋_B` is a set-model of lean-pool's typing theory of `SB`. -/
theorem isSetModel_typingB (h : TB.IsSetModel M) : SB.typing.IsSetModel M := by
  have hc (x : Fin 1 → M) : ∃ a, x = fun _ => a :=
    ⟨x 0, funext fun i => congrArg x (Subsingleton.elim i 0)⟩
  rintro _ ⟨a, rfl⟩
  cases a with
  | exh =>
    intro (x : Fin 1 → M) _
    obtain ⟨s, hs⟩ := h _ (Set.mem_range_self (f := axB) BAx.exh) x trivial
    exact ⟨s, hs⟩
  | disj s t hst =>
    exact fun (x : Fin 1 → M) hx => (GeometricFormula.realize_bot _
      (h _ (Set.mem_range_self (f := axB) (BAx.disj s t hst)) x (And.intro hx.1 hx.2))).elim
  | func dom cod f =>
    cases f with
    | attr g =>
      intro (x : Fin 1 → M) hx
      have hx := (ManySorted.realize_typed (S := SB) (fun _ : Fin 1 => g.source) x).1 hx 0
      obtain ⟨a, rfl⟩ := hc x
      exact h _ (Set.mem_range_self (f := axB) (BAx.ty g)) (fun _ => a) hx
  | junk dom cod f i s hs =>
    cases f with
    | attr g =>
      intro (x : Fin 1 → M) hx
      obtain ⟨a, rfl⟩ := hc x
      exact h _ (Set.mem_range_self (f := axB) (BAx.idt g s hs)) (fun _ => a) hx
  | rel dom R => exact Empty.elim R

/-- The many-sorted structure of a set-model of `𝕋_B` (lean-pool, `ManySorted.decode`): each sort
is the subtype of the elements of that sort. -/
def decB (h : TB.IsSetModel M) : PreModelB :=
  ofStructB (ManySorted.decode (isSetModel_typingB h))

/-- The model of `𝕋_B` (in the sense of `PartMaterial`) of a set-model of `𝕋_B`. -/
def decModelB (h : TB.IsSetModel M) : ModelB where
  toPreModelB := decB h
  inj := fun (m m' : {x : M // ManySorted.HasSort (S := SB) BSort.mat x}) hmm' =>
    Subtype.ext (h _ (Set.mem_range_self (f := axB) BAx.inj) ![m.1, m'.1]
      (And.intro m.2 (And.intro m'.2 (congrArg Subtype.val hmm'))))
  surj := fun (m : {x : M // ManySorted.HasSort (S := SB) BSort.mat x}) => by
    obtain ⟨a, ha, hma⟩ := h _ (Set.mem_range_self (f := axB) BAx.surj) (fun _ => m.1) m.2
    exact ⟨Subtype.mk a ha, Subtype.ext hma⟩

end DecodeB

/-! ## Proposition 5.1 in every sheaf topos -/

section Sheaf

universe u

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

/-- A sheaf topos has effective-epi/mono factorisations, since it is regular (lean-pool,
`regular_sheaf`). -/
theorem hasEffectiveEpiMonoFactorisations_sheaf :
    Categorical.HasEffectiveEpiMonoFactorisations (Sheaf J (Type u)) :=
  inferInstance

/-- **Proposition 5.1 in every sheaf topos.** For every small site `(C, J)`, flattening is an
equivalence between the categories of models of `𝕋_B` and of `𝕋_A` in `Sh(C, J)`. -/
theorem nonempty_equivalence_sheaf :
    Nonempty (Categorical.ModelB (Sheaf J (Type u)) ≌ Categorical.ModelA (Sheaf J (Type u))) :=
  Categorical.nonempty_equivalence

/-- **The restoring axiom in every sheaf topos** (§5.2.4). A structure of the signature of `𝕋_A`
in `Sh(C, J)` is isomorphic to the flattening of a model of `𝕋_B` iff it satisfies the FD. -/
theorem exists_iso_flatten_iff_sheaf (N : Categorical.PreModelA (Sheaf J (Type u))) :
    (∃ M : Categorical.ModelB (Sheaf J (Type u)), Nonempty (M.toPreModelB.flatten ≅ N)) ↔
      N.FD :=
  Categorical.exists_iso_flatten_iff N

/-- **Minimality of the FD in every sheaf topos.** Among iso-closed conditions on structures of
`𝕋_{A'}` in `Sh(C, J)`, a condition all of whose models come from `𝕋_B` implies the FD, and the
FD implies every condition satisfied by all flattenings. -/
theorem fd_of_restoring_sheaf (P : Categorical.PreModelA (Sheaf J (Type u)) → Prop)
    (hP : ∀ N, P N → ∃ M : Categorical.ModelB (Sheaf J (Type u)),
      Nonempty (M.toPreModelB.flatten ≅ N))
    (hiso : ∀ {N N' : Categorical.PreModelA (Sheaf J (Type u))}, (N ≅ N') → P N → P N')
    (hflat : ∀ M : Categorical.ModelB (Sheaf J (Type u)), P M.toPreModelB.flatten)
    (N : Categorical.PreModelA (Sheaf J (Type u))) : P N ↔ N.FD :=
  ⟨fun h ↦ Categorical.fd_of_restoring P hP h, fun h ↦ Categorical.of_fd_of_flatten P hiso hflat h⟩

end Sheaf

/-! ## Proposition 5.1 at the level of classifying topoi -/

/-- `𝕋_A` and `𝕋_B` have classifying sites (lean-pool, `exists_isClassifyingSite`), and they are
Morita equivalent iff the two topoi of sheaves are equivalent. -/
theorem moritaEquivalent_TA_TB_iff :
    ∃ (C D : Type) (_ : SmallCategory C) (_ : SmallCategory D) (J : GrothendieckTopology C)
      (K : GrothendieckTopology D) (U : CatStructure LA (Sheaf J Type))
      (V : CatStructure LB (Sheaf K Type)),
      IsClassifyingSite TA J U ∧ IsClassifyingSite TB K V ∧
        (MoritaEquivalent TA TB ↔ Nonempty (Sheaf J Type ≌ Sheaf K Type)) := by
  obtain ⟨C, _, J, U, hU⟩ := exists_isClassifyingSite (L := LA) TA
  obtain ⟨D, _, K, V, hV⟩ := exists_isClassifyingSite (L := LB) TB
  exact ⟨C, D, inferInstance, inferInstance, J, K, U, V, hU, hV, hU.moritaEquivalent_iff hV⟩

/-- What Proposition 5.1 at the level of topoi would give: a Morita equivalence between `𝕋_A`
and `𝕋_B` identifies their quotients (lean-pool, `MoritaEquivalent.exists_orderIso_quotients`). -/
theorem exists_orderIso_quotients_of_moritaEquivalent (h : MoritaEquivalent TA TB) :
    ∃ Ψ : TA.Quotients ≃o TB.Quotients, ∀ (T₁ : TA.QuotientTheory) (T₂ : TB.QuotientTheory),
      Ψ (toAntisymmetrization _ T₁) = toAntisymmetrization _ T₂ →
        MoritaEquivalent T₁.val T₂.val :=
  h.exists_orderIso_quotients

/-! ## The FD as the largest subtopos (§4.5, §5.2.4) -/

/-- **The FD cuts out the largest subtopos in which it holds.** On a classifying site
`(C, J, U)` of `𝕋_{A'}`:
* `quotientTopology U TA ≥ J` classifies `𝕋_A`, with the sheafified generic model;
* for every topology `J₁ ≥ J`, the generic model sheafified for `J₁` satisfies the FD iff
  `quotientTopology U TA ≤ J₁`, that is, iff the subtopos `Sh(C, J₁)` lies in
  `Sh(C, quotientTopology U TA)`: the latter is the largest subtopos of the classifying topos of
  `𝕋_{A'}` in which the FD holds;
* every inverse image `F` out of `Sh(C, J)` sending the generic model to a model of `𝕋_A` has a
  right adjoint with values in the sheaves for `quotientTopology U TA`: the geometric morphism
  factors through that subtopos. -/
theorem fd_largestSubtopos :
    ∃ (C : Type) (_ : SmallCategory C) (J : GrothendieckTopology C)
      (U : CatStructure LA (Sheaf J Type)),
      IsClassifyingSite TAPre J U ∧
      IsClassifyingSite TA (quotientTopology U TA)
        (U.map (sheafToPresheaf J Type ⋙ presheafToSheaf (quotientTopology U TA) Type)) ∧
      (∀ J₁ : GrothendieckTopology C, J ≤ J₁ →
        ((U.map (sheafToPresheaf J Type ⋙ presheafToSheaf J₁ Type)).IsModel TA ↔
          quotientTopology U TA ≤ J₁)) ∧
      ∀ (D : Type) [SmallCategory D] (K : GrothendieckTopology D)
        (F : Sheaf J Type ⥤ Sheaf K Type) [PreservesFiniteLimits F] [F.IsLeftAdjoint],
        (U.map F).IsModel TA → ∀ Y : Sheaf K Type,
          Presheaf.IsSheaf (quotientTopology U TA) (F.rightAdjoint.obj Y).obj := by
  obtain ⟨C, _, J, U, hU⟩ := exists_isClassifyingSite (L := LA) TAPre
  exact ⟨C, inferInstance, J, U, hU, hU.quotient TAPre_subset_TA,
    fun _ h => isModel_sheafify_iff_quotientTopology_le U TA h,
    fun D _ K F _ _ hF Y => isSheaf_rightAdjoint_of_isModel U TA F hF Y⟩

end PaviotBridges.Paviot2026.Classifying
