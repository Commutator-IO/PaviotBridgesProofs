/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import PaviotBridges.Paviot2026.PartMaterial
public import PaviotBridges.Paviot2026.Categorical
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
* `EncA`, `EncB`: the one-sorted structure of a many-sorted structure (the disjoint union of its
  sorts); `decA`, `decModelA`, `decB`, `decModelB`: the many-sorted structure of a model.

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
  sheaves; `exists_orderIso_quotients_of_moritaEquivalent`: what it would give, the bridge
  between their quotients;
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

## What is not proved

Proposition 5.1 holds in every sheaf topos for the many-sorted models of `Paviot2026.Categorical`
(`nonempty_equivalence_sheaf`). The Morita equivalence `MoritaEquivalent TA TB` is still not
proved. By `moritaEquivalent_TA_TB_iff` it amounts to an equivalence between the two topoi of
sheaves. `Paviot2026.ClassifyingMorita` reduces it to translations between the one-sorted
structures of `LA` and `LB` that are natural in the topos and inverse to each other on models
(`moritaEquivalent_TA_TB_of_translations`). It also decodes one-sorted models of `TA` and `TB` in
a topos of sheaves into many-sorted models (`decodeModelA`, `decodeModelB`). The encoding, the
round trips and the naturality are still missing; that module lists them.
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

/-! ## The encoding of a structure of the signature of `𝕋_A` -/

/-- The one-sorted carrier of a structure of the signature of `𝕋_A`: the disjoint union of its
sorts. -/
abbrev EncA (N : PreModelA) : Type := N.Part ⊕ N.Str ⊕ N.Re

namespace EncA

variable (N : PreModelA)

/-- The sort of an element of the encoding. -/
def sortOf : EncA N → ASort
  | .inl _ => .part
  | .inr (.inl _) => .str
  | .inr (.inr _) => .re

/-- Extends a function on parts by the identity on the other sorts. -/
def onPart (g : N.Part → EncA N) : EncA N → EncA N
  | .inl p => g p
  | a => a

/-- The interpretation of the attributes. -/
def funMap : {n : ℕ} → AFunc n → (Fin n → EncA N) → EncA N
  | _, .pid, xs => onPart N (fun p => .inr (.inl (N.pid p))) (xs 0)
  | _, .pname, xs => onPart N (fun p => .inr (.inl (N.pname p))) (xs 0)
  | _, .matDesig, xs => onPart N (fun p => .inr (.inl (N.matDesig p))) (xs 0)
  | _, .manuf, xs => onPart N (fun p => .inr (.inl (N.manuf p))) (xs 0)
  | _, .matDensity, xs => onPart N (fun p => .inr (.inr (N.matDensity p))) (xs 0)
  | _, .mass, xs => onPart N (fun p => .inr (.inr (N.mass p))) (xs 0)

/-- The interpretation of the sort predicates. -/
def relMap : {n : ℕ} → ARel n → (Fin n → EncA N) → Prop
  | _, .is s, xs => sortOf N (xs 0) = s

end EncA

/-- The encoding as an `LA`-structure. -/
instance (N : PreModelA) : LA.Structure (EncA N) where
  funMap := EncA.funMap N
  RelMap := EncA.relMap N

namespace EncA

variable (N : PreModelA)

/-- The attributes map parts to their target sort. -/
theorem sortOf_funMap (f : AFunc 1) (a : EncA N) (h : sortOf N a = .part) :
    sortOf N (funMap N f fun _ => a) = f.target := by
  rcases a with _ | _ | _ <;> cases f <;> first | rfl | cases h

/-- The attributes are the identity outside the sort of parts. -/
theorem funMap_eq_self (f : AFunc 1) (a : EncA N) (h : sortOf N a ≠ .part) :
    funMap N f (fun _ => a) = a := by
  rcases a with _ | _ | _ <;> cases f <;> first | rfl | exact absurd rfl h

/-- Every element has a sort. -/
theorem exists_sortOf (a : EncA N) : ∃ s, sortOf N a = s :=
  ⟨_, rfl⟩

/-- No element has two different sorts. -/
theorem not_sortOf_and (s t : ASort) (hst : s ≠ t) (a : EncA N)
    (h : sortOf N a = s ∧ sortOf N a = t) : False :=
  hst (h.1.symm.trans h.2)

/-- The FD of `N` gives the FD sequent in the encoding. -/
theorem funMap_matDensity_eq (hfd : N.FD) (a b : EncA N)
    (h : sortOf N a = .part ∧ sortOf N b = .part ∧
      funMap N .matDesig (fun _ => a) = funMap N .matDesig (fun _ => b)) :
    funMap N .matDensity (fun _ => a) = funMap N .matDensity (fun _ => b) := by
  obtain ⟨ha, hb, hab⟩ := h
  rcases a with p | _ | _
  · rcases b with q | _ | _
    · exact congrArg (fun x => (Sum.inr (Sum.inr x) : EncA N))
        (hfd p q (Sum.inl_injective (Sum.inr_injective hab)))
    · cases hb
    · cases hb
  · cases ha
  · cases ha

end EncA

/-- The encoding of a structure of the signature of `𝕋_A` is a set-model of `𝕋_{A'}`. -/
theorem isSetModel_encA (N : PreModelA) : TAPre.IsSetModel (EncA N) := by
  intro σ hσ
  obtain ⟨a, rfl⟩ := Set.mem_range.1 hσ
  cases a with
  | ty f => exact fun (x : Fin 1 → EncA N) hx => EncA.sortOf_funMap N f (x 0) hx
  | exh => exact fun (x : Fin 1 → EncA N) _ => EncA.exists_sortOf N (x 0)
  | disj s t hst =>
    exact fun (x : Fin 1 → EncA N) hx => (EncA.not_sortOf_and N s t hst (x 0) hx).elim
  | idt f s hs =>
    exact fun (x : Fin 1 → EncA N) hx =>
      EncA.funMap_eq_self N f (x 0) fun h => hs ((show _ = s from hx).symm.trans h)

/-- The encoding of a structure of the signature of `𝕋_A` is a set-model of `𝕋_A` iff the
structure satisfies the FD. -/
theorem isSetModel_encA_iff (N : PreModelA) : TA.IsSetModel (EncA N) ↔ N.FD := by
  constructor
  · intro h p q hpq
    have := h fdSeq (Set.mem_insert _ _) ![(Sum.inl p : EncA N), Sum.inl q]
      (And.intro rfl (And.intro rfl (congrArg (fun s => (Sum.inr (Sum.inl s) : EncA N)) hpq)))
    exact Sum.inr_injective (Sum.inr_injective this)
  · intro hfd σ hσ
    rcases Set.mem_insert_iff.1 hσ with rfl | hσ
    · exact fun (x : Fin 2 → EncA N) hx => EncA.funMap_matDensity_eq N hfd (x 0) (x 1) hx
    · exact isSetModel_encA N σ hσ

/-- In the categorical semantics of lean-pool, in the topos `Type`: the encoding of a structure
of the signature of `𝕋_A` is a model of `𝕋_A` iff the structure satisfies the FD. -/
theorem isModel_ofStructure_encA_iff (N : PreModelA) :
    (CatStructure.ofStructure (L := LA) (EncA N)).IsModel TA ↔ N.FD :=
  (CatStructure.isModel_ofStructure_iff TA (EncA N)).trans (isSetModel_encA_iff N)

/-! ## The many-sorted structure of a set-model of `𝕋_A` -/

section DecodeA

variable {M : Type} [LA.Structure M]

/-- An element of `M` has sort `s`. -/
def HasA (s : ASort) (x : M) : Prop :=
  FirstOrder.Language.Structure.RelMap (L := LA) (ARel.is s) fun _ : Fin 1 => x

/-- An attribute applied to an element of `M`. -/
def appA (f : AFunc 1) (x : M) : M :=
  FirstOrder.Language.Structure.funMap (L := LA) f fun _ : Fin 1 => x

/-- In a set-model of `𝕋_{A'}`, the attributes map parts to their target sort. -/
theorem hasA_appA (h : TAPre.IsSetModel M) (f : AFunc 1) (x : M) (hx : HasA .part x) :
    HasA f.target (appA f x) :=
  h _ (Set.mem_range_self (f := axA) (AAx.ty f)) (fun _ => x) hx

/-- The many-sorted structure of a set-model of `𝕋_{A'}`: each sort is the subtype of the
elements of that sort. -/
def decA (h : TAPre.IsSetModel M) : PreModelA where
  Part := {x : M // HasA .part x}
  Str := {x : M // HasA .str x}
  Re := {x : M // HasA .re x}
  pid p := ⟨appA .pid p.1, hasA_appA h .pid p.1 p.2⟩
  pname p := ⟨appA .pname p.1, hasA_appA h .pname p.1 p.2⟩
  matDesig p := ⟨appA .matDesig p.1, hasA_appA h .matDesig p.1 p.2⟩
  manuf p := ⟨appA .manuf p.1, hasA_appA h .manuf p.1 p.2⟩
  matDensity p := ⟨appA .matDensity p.1, hasA_appA h .matDensity p.1 p.2⟩
  mass p := ⟨appA .mass p.1, hasA_appA h .mass p.1 p.2⟩

/-- A set-model of `𝕋_A` is a set-model of `𝕋_{A'}`. -/
theorem isSetModel_TAPre (h : TA.IsSetModel M) : TAPre.IsSetModel M :=
  fun σ hσ => h σ (TAPre_subset_TA hσ)

/-- The model of `𝕋_A` (in the sense of `PartMaterial`) of a set-model of `𝕋_A`. -/
def decModelA (h : TA.IsSetModel M) : ModelA where
  toPreModelA := decA (isSetModel_TAPre h)
  fd := fun (p q : {x : M // HasA .part x}) hpq =>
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

/-! ## The encoding of a structure of the signature of `𝕋_B` -/

/-- The one-sorted carrier of a structure of the signature of `𝕋_B`. -/
abbrev EncB (M : PreModelB) : Type := M.Part ⊕ M.Mat ⊕ M.Str ⊕ M.Re

namespace EncB

variable (M : PreModelB)

/-- The sort of an element of the encoding. -/
def sortOf : EncB M → BSort
  | .inl _ => .part
  | .inr (.inl _) => .mat
  | .inr (.inr (.inl _)) => .str
  | .inr (.inr (.inr _)) => .re

/-- Extends a function on parts by the identity on the other sorts. -/
def onPart (g : M.Part → EncB M) : EncB M → EncB M
  | .inl p => g p
  | a => a

/-- Extends a function on materials by the identity on the other sorts. -/
def onMat (g : M.Mat → EncB M) : EncB M → EncB M
  | .inr (.inl m) => g m
  | a => a

/-- The interpretation of the attributes. -/
def funMap : {n : ℕ} → BFunc n → (Fin n → EncB M) → EncB M
  | _, .pid, xs => onPart M (fun p => .inr (.inr (.inl (M.pid p)))) (xs 0)
  | _, .pname, xs => onPart M (fun p => .inr (.inr (.inl (M.pname p)))) (xs 0)
  | _, .manuf, xs => onPart M (fun p => .inr (.inr (.inl (M.manuf p)))) (xs 0)
  | _, .partMat, xs => onPart M (fun p => .inr (.inl (M.partMat p))) (xs 0)
  | _, .mass, xs => onPart M (fun p => .inr (.inr (.inr (M.mass p)))) (xs 0)
  | _, .desig, xs => onMat M (fun m => .inr (.inr (.inl (M.desig m)))) (xs 0)
  | _, .dens, xs => onMat M (fun m => .inr (.inr (.inr (M.dens m)))) (xs 0)

/-- The interpretation of the sort predicates. -/
def relMap : {n : ℕ} → BRel n → (Fin n → EncB M) → Prop
  | _, .is s, xs => sortOf M (xs 0) = s

end EncB

/-- The encoding as an `LB`-structure. -/
instance (M : PreModelB) : LB.Structure (EncB M) where
  funMap := EncB.funMap M
  RelMap := EncB.relMap M

namespace EncB

variable (M : PreModelB)

/-- The attributes map their source sort to their target sort. -/
theorem sortOf_funMap (f : BFunc 1) (a : EncB M) (h : sortOf M a = f.source) :
    sortOf M (funMap M f fun _ => a) = f.target := by
  rcases a with _ | _ | _ | _ <;> cases f <;> first | rfl | cases h

/-- The attributes are the identity outside their source sort. -/
theorem funMap_eq_self (f : BFunc 1) (a : EncB M) (h : sortOf M a ≠ f.source) :
    funMap M f (fun _ => a) = a := by
  rcases a with _ | _ | _ | _ <;> cases f <;> first | rfl | exact absurd rfl h

/-- Every element has a sort. -/
theorem exists_sortOf (a : EncB M) : ∃ s, sortOf M a = s :=
  ⟨_, rfl⟩

/-- No element has two different sorts. -/
theorem not_sortOf_and (s t : BSort) (hst : s ≠ t) (a : EncB M)
    (h : sortOf M a = s ∧ sortOf M a = t) : False :=
  hst (h.1.symm.trans h.2)

/-- `designation` injective gives the injectivity axiom in the encoding. -/
theorem eq_of_funMap_desig_eq (hinj : Function.Injective M.desig) (a b : EncB M)
    (h : sortOf M a = .mat ∧ sortOf M b = .mat ∧
      funMap M .desig (fun _ => a) = funMap M .desig (fun _ => b)) :
    a = b := by
  obtain ⟨ha, hb, hab⟩ := h
  rcases a with _ | m | _ | _
  · cases ha
  · rcases b with _ | m' | _ | _
    · cases hb
    · exact congrArg (fun x => (Sum.inr (Sum.inl x) : EncB M))
        (hinj (Sum.inl_injective (Sum.inr_injective (Sum.inr_injective hab))))
    · cases hb
    · cases hb
  · cases ha
  · cases ha

/-- `part_mat` surjective gives the surjectivity axiom in the encoding. -/
theorem exists_funMap_partMat_eq (hsurj : Function.Surjective M.partMat) (x : Fin 1 → EncB M)
    (h : sortOf M (x 0) = .mat) :
    ∃ b : EncB M, sortOf M b = .part ∧ funMap M .partMat (fun _ => b) = x 0 := by
  generalize x 0 = a at h ⊢
  rcases a with _ | m | _ | _
  · cases h
  · obtain ⟨p, hp⟩ := hsurj m
    exact ⟨Sum.inl p, rfl, congrArg (fun y => (Sum.inr (Sum.inl y) : EncB M)) hp⟩
  · cases h
  · cases h

end EncB

/-- The encoding of a model of `𝕋_B` (in the sense of `PartMaterial`) is a set-model of the
encoded `𝕋_B`. -/
theorem isSetModel_encB (M : ModelB) : TB.IsSetModel (EncB M.toPreModelB) := by
  intro σ hσ
  obtain ⟨a, rfl⟩ := Set.mem_range.1 hσ
  cases a with
  | ty f => exact fun (x : Fin 1 → EncB M.toPreModelB) hx => EncB.sortOf_funMap _ f (x 0) hx
  | exh => exact fun (x : Fin 1 → EncB M.toPreModelB) _ => EncB.exists_sortOf _ (x 0)
  | disj s t hst =>
    exact fun (x : Fin 1 → EncB M.toPreModelB) hx =>
      (EncB.not_sortOf_and _ s t hst (x 0) hx).elim
  | idt f s hs =>
    exact fun (x : Fin 1 → EncB M.toPreModelB) hx =>
      EncB.funMap_eq_self _ f (x 0) fun h => hs ((show _ = s from hx).symm.trans h)
  | inj =>
    exact fun (x : Fin 2 → EncB M.toPreModelB) hx =>
      EncB.eq_of_funMap_desig_eq _ M.inj (x 0) (x 1) hx
  | surj =>
    exact fun (x : Fin 1 → EncB M.toPreModelB) hx =>
      EncB.exists_funMap_partMat_eq _ M.surj x hx

/-- The same in the categorical semantics of lean-pool, in the topos `Type`. -/
theorem isModel_ofStructure_encB (M : ModelB) :
    (CatStructure.ofStructure (L := LB) (EncB M.toPreModelB)).IsModel TB :=
  (CatStructure.isModel_ofStructure_iff TB _).2 (isSetModel_encB M)

/-! ## The many-sorted structure of a set-model of `𝕋_B` -/

section DecodeB

variable {M : Type} [LB.Structure M]

/-- An element of `M` has sort `s`. -/
def HasB (s : BSort) (x : M) : Prop :=
  FirstOrder.Language.Structure.RelMap (L := LB) (BRel.is s) fun _ : Fin 1 => x

/-- An attribute applied to an element of `M`. -/
def appB (f : BFunc 1) (x : M) : M :=
  FirstOrder.Language.Structure.funMap (L := LB) f fun _ : Fin 1 => x

/-- In a set-model of `𝕋_B`, the attributes map their source sort to their target sort. -/
theorem hasB_appB (h : TB.IsSetModel M) (f : BFunc 1) (x : M) (hx : HasB f.source x) :
    HasB f.target (appB f x) :=
  h _ (Set.mem_range_self (f := axB) (BAx.ty f)) (fun _ => x) hx

/-- The many-sorted structure of a set-model of `𝕋_B`. -/
def decB (h : TB.IsSetModel M) : PreModelB where
  Part := {x : M // HasB .part x}
  Mat := {x : M // HasB .mat x}
  Str := {x : M // HasB .str x}
  Re := {x : M // HasB .re x}
  pid p := ⟨appB .pid p.1, hasB_appB h .pid p.1 p.2⟩
  pname p := ⟨appB .pname p.1, hasB_appB h .pname p.1 p.2⟩
  manuf p := ⟨appB .manuf p.1, hasB_appB h .manuf p.1 p.2⟩
  partMat p := ⟨appB .partMat p.1, hasB_appB h .partMat p.1 p.2⟩
  mass p := ⟨appB .mass p.1, hasB_appB h .mass p.1 p.2⟩
  desig m := ⟨appB .desig m.1, hasB_appB h .desig m.1 m.2⟩
  dens m := ⟨appB .dens m.1, hasB_appB h .dens m.1 m.2⟩

/-- The model of `𝕋_B` (in the sense of `PartMaterial`) of a set-model of `𝕋_B`. -/
def decModelB (h : TB.IsSetModel M) : ModelB where
  toPreModelB := decB h
  inj := fun (m m' : {x : M // HasB .mat x}) hmm' =>
    Subtype.ext (h _ (Set.mem_range_self (f := axB) BAx.inj) ![m.1, m'.1]
      (And.intro m.2 (And.intro m'.2 (congrArg Subtype.val hmm'))))
  surj := fun (m : {x : M // HasB .mat x}) => by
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
  refine ⟨C, inferInstance, J, U, hU, hU.quotient TAPre_subset_TA, fun J₁ h => ?_,
    fun D _ K F _ _ hF Y => isSheaf_rightAdjoint_of_isModel U TA F hF Y⟩
  have := isLeftAdjoint_sheafify h
  rw [U.isModel_map_iff_isIso (sheafToPresheaf J Type ⋙ presheafToSheaf J₁ Type) TA,
    quotientTopology_le_iff U TA h]

end PaviotBridges.Paviot2026.Classifying
