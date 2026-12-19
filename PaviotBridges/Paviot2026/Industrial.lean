/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib

/-!
# The eBOM, mBOM and sBOM bridges (Paviot–Fortineau–Lamouri 2026, Section 6)

Section 6 of arXiv:2612.25357v1 encodes three lifecycle views as geometric theories `𝕋_E`
(engineering), `𝕋_M` (manufacturing) and `𝕋_S` (service), with 16 sorts, 77 function symbols and
33 axioms, and two bridges `𝕋_E ↔ 𝕋_M` (11 axioms B1–B11) and `𝕋_M ↔ 𝕋_S` (12 axioms C1–C12),
checked with Z3. The full encodings (`theories_ebom_mbom_sbom.py`, `bridge_ebom_mbom.py`,
`bridge_mbom_sbom.py`, `composition_bridge.py`) are not public. This file keeps only the
symbols and axioms that the paper prints: TE-1, TE-2, TE-3, TE-5, the conditional surjectivity
(1) of `𝕋_M`, the conditional surjectivity (2) of `𝕋_S`, B1, B2, B3, B5, B6, B9 (Table 7),
C1, C5 and C8. The base sorts `Str`, `Re` are shared by the three views, as the bridge
equations require, and `make`, `buy` are two distinct strings (the paper's enumeration
constants).

Each solver verdict of Tables 8, 9 and 15 whose content the paper states is derived from the
printed axioms, for all structures in `Type`. Several of them are immediate from a single
axiom: the make/buy obstruction (B5 in Table 8, first row of Table 15) is axiom B9 together with
`make ≠ buy`, and the repairable obstruction (C3, second row of Table 15) is axiom C5. The
obstructions are thus assumptions of the bridges rather than consequences of the view theories.
-/

@[expose] public section

namespace PaviotBridges.Paviot2026.Industrial

/-- The printed part of `𝕋_E` (Section 6.2.1). -/
structure EngView (Str Re : Type) where
  DesignPart : Type
  EngMaterial : Type
  dpId : DesignPart → Str
  dpName : DesignPart → Str
  dpMatRef : DesignPart → EngMaterial
  emDesignation : EngMaterial → Str
  emDensity : EngMaterial → Re
  /-- TE-1: `dp_id` identifies parts. -/
  te1 : Function.Injective dpId
  /-- TE-2: `em_designation` identifies materials. -/
  te2 : Function.Injective emDesignation
  /-- TE-3: designation determines density. -/
  te3 : ∀ m₁ m₂, emDesignation m₁ = emDesignation m₂ → emDensity m₁ = emDensity m₂
  /-- TE-5: every material is referenced. -/
  te5 : Function.Surjective dpMatRef

/-- The printed part of `𝕋_M` (Section 6.2.2). -/
structure ManufView (Str Re : Type) (make : Str) where
  ManufItem : Type
  RawMaterial : Type
  RoutingStep : Type
  miItemId : ManufItem → Str
  miItemName : ManufItem → Str
  miMakeOrBuy : ManufItem → Str
  rsItemRef : RoutingStep → ManufItem
  rsConsumedMat : RoutingStep → RawMaterial
  rmRawMatName : RawMaterial → Str
  rmRawMatDensity : RawMaterial → Re
  /-- (1): every "make" item has a routing step. -/
  makeSurj : ∀ mi, miMakeOrBuy mi = make → ∃ rs, rsItemRef rs = mi

/-- The printed part of `𝕋_S` (Section 6.2.3). -/
structure ServView (Str : Type) where
  ServUnit : Type
  SpareKit : Type
  MaintTask : Type
  suId : ServUnit → Str
  suIsRepairable : ServUnit → Bool
  mtSuRef : MaintTask → ServUnit
  skKitName : SpareKit → Str
  /-- (2): every repairable unit has a maintenance task. -/
  repairableSurj : ∀ su, suIsRepairable su = true → ∃ mt, mtSuRef mt = su

variable {Str Re : Type} {make buy : Str}

/-- The printed part of the bridge `𝕋_E ↔ 𝕋_M` (Section 6.3, Table 7). -/
structure BridgeEM (E : EngView Str Re) (M : ManufView Str Re make) where
  φ : E.DesignPart → M.ManufItem
  ψ : E.EngMaterial → M.RawMaterial
  /-- The Skolem witness for (1). -/
  σ : E.DesignPart → M.RoutingStep
  b1 : ∀ p, E.dpId p = M.miItemId (φ p)
  b2 : ∀ p, E.dpName p = M.miItemName (φ p)
  b3 : ∀ p, ψ (E.dpMatRef p) = M.rsConsumedMat (σ p)
  b5 : ∀ m, E.emDesignation m = M.rmRawMatName (ψ m)
  b6 : ∀ m, E.emDensity m = M.rmRawMatDensity (ψ m)
  b9 : ∀ p, M.miMakeOrBuy (φ p) = make

/-- The printed part of the bridge `𝕋_M ↔ 𝕋_S` (Section 6.4). -/
structure BridgeMS (M : ManufView Str Re make) (S : ServView Str) where
  α : M.ManufItem → S.ServUnit
  β : M.RawMaterial → S.SpareKit
  γ : M.RoutingStep → S.MaintTask
  c1 : ∀ mi, M.miItemId mi = S.suId (α mi)
  c5 : ∀ mi, S.suIsRepairable (α mi) = true
  c8 : ∀ rm, M.rmRawMatName rm = S.skKitName (β rm)

variable {E : EngView Str Re} {M : ManufView Str Re make} {S : ServView Str}

namespace BridgeEM

variable (B : BridgeEM E M)

/-- **B5 (unsat), the make/buy obstruction.** No design part is bridged to a "buy" item. It is
axiom B9 with `make ≠ buy`. -/
theorem miMakeOrBuy_ne_buy (hmb : make ≠ buy) (p : E.DesignPart) : M.miMakeOrBuy (B.φ p) ≠ buy :=
  fun h ↦ hmb ((B.b9 p).symm.trans h)

/-- The O-ring of Table 6, or any "buy" item, lies outside the image of `φ`. -/
theorem not_mem_range_φ_of_buy (hmb : make ≠ buy) (mi : M.ManufItem)
    (h : M.miMakeOrBuy mi = buy) : mi ∉ Set.range B.φ := by
  rintro ⟨p, rfl⟩
  exact B.miMakeOrBuy_ne_buy hmb p h

/-- **B7 (unsat).** Material injectivity transfers through `ψ`. -/
theorem ψ_injective : Function.Injective B.ψ := fun m₁ m₂ h ↦
  E.te2 (by rw [B.b5, B.b5, h])

/-- Part identity transfers through `φ` (from TE-1 and B1). -/
theorem φ_injective : Function.Injective B.φ := fun p₁ p₂ h ↦
  E.te1 (by rw [B.b1, B.b1, h])

/-- **B2 (unsat).** The bridge carries the material functional dependency across the theory
boundary: on raw materials coming from engineering materials, the name determines the density. -/
theorem rmRawMatDensity_eq (m₁ m₂ : E.EngMaterial)
    (h : M.rmRawMatName (B.ψ m₁) = M.rmRawMatName (B.ψ m₂)) :
    M.rmRawMatDensity (B.ψ m₁) = M.rmRawMatDensity (B.ψ m₂) := by
  rw [← B.b6, ← B.b6]
  exact E.te3 _ _ (by rw [B.b5, B.b5, h])

/-- Every bridged item has a routing step, as (1) requires; `σ` is not needed for this. -/
theorem exists_routingStep (p : E.DesignPart) : ∃ rs, M.rsItemRef rs = B.φ p :=
  M.makeSurj _ (B.b9 p)

end BridgeEM

namespace BridgeMS

variable (C : BridgeMS M S)

/-- **C3 (unsat), the repairable obstruction.** No manufactured item is bridged to a
non-repairable unit. It is axiom C5. -/
theorem suIsRepairable_ne_false (mi : M.ManufItem) : S.suIsRepairable (C.α mi) ≠ false := by
  rw [C.c5]
  exact Bool.true_ne_false

/-- Every bridged unit has a maintenance task, as (2) requires. -/
theorem exists_maintTask (mi : M.ManufItem) : ∃ mt, S.mtSuRef mt = C.α mi :=
  S.repairableSurj _ (C.c5 mi)

end BridgeMS

section Composition

variable (B : BridgeEM E M) (C : BridgeMS M S)

/-- **D2 (unsat).** End to end, a design part keeps its identifier in the service view. -/
theorem dpId_eq_suId (p : E.DesignPart) : E.dpId p = S.suId (C.α (B.φ p)) := by
  rw [B.b1, C.c1]

/-- **D4 (unsat).** Material traceability: an engineering material's designation is the name of
the spare kit it becomes. -/
theorem emDesignation_eq_skKitName (m : E.EngMaterial) :
    E.emDesignation m = S.skKitName (C.β (B.ψ m)) := by
  rw [B.b5, C.c8]

/-- Composed part identity: `α ∘ φ` is injective (TE-1, B1, C1). -/
theorem αφ_injective (p₁ p₂ : E.DesignPart) (h : C.α (B.φ p₁) = C.α (B.φ p₂)) : p₁ = p₂ :=
  E.te1 (by rw [dpId_eq_suId B C, dpId_eq_suId B C, h])

/-- Composed material identity: `β ∘ ψ` is injective (TE-2, B5, C8). -/
theorem βψ_injective : Function.Injective (fun m ↦ C.β (B.ψ m)) := fun m₁ m₂ h ↦
  E.te2 (by
    rw [emDesignation_eq_skKitName B C, emDesignation_eq_skKitName B C]
    exact congrArg S.skKitName h)

/-- **D5 (unsat), the composed obstruction.** A design part is bridged only to a "make" item and
a repairable unit (Table 15, third row). -/
theorem composed_conditions (p : E.DesignPart) :
    M.miMakeOrBuy (B.φ p) = make ∧ S.suIsRepairable (C.α (B.φ p)) = true :=
  ⟨B.b9 p, C.c5 _⟩

end Composition

end PaviotBridges.Paviot2026.Industrial
