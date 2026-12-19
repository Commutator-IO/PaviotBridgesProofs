/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import PaviotBridges.SBOM.Basic

/-!
# A real SBOM: Keycloak 26.0.7 seen by Syft in SPDX and CycloneDX

Syft 1.58.0 was run on the container image `quay.io/keycloak/keycloak:26.0.7` (arm64) with both
outputs, SPDX 2.3 JSON and CycloneDX 1.7 JSON. The comparison script `scripts/sbom_compare.py`
reports, on that run:

* 490 SPDX packages with 473 distinct package URLs; the CycloneDX file has 489 libraries and one
  operating system with a package URL (472 distinct), plus 3951 file components without one;
* every package URL of CycloneDX is in SPDX; the one SPDX-only URL is the image itself, which
  CycloneDX puts in its metadata instead of its component list;
* the dependency relation is the same on both sides: 128 SPDX `DEPENDENCY_OF` relationships and
  128 CycloneDX `dependsOn` edges, equal as sets of URL pairs (in opposite directions);
* the functional dependency `purl ↦ (name, version, supplier)` (`SpdxDoc.PurlFD`) fails in the
  SPDX file for 10 package URLs, and in every case only because one copy of the package has
  supplier `NOASSERTION` and the other a named organisation.

These counts come from the script, not from Lean. Lean proves the two facts they illustrate:

* `commonsCodec_not_purlFD`: the extract for `commons-codec 1.17.1`, two packages with the same
  URL and suppliers `NOASSERTION` and `Organization: The Apache Software Foundation`, violates
  the strict dependency, so by `SpdxDoc.exists_componentTable_iff` no component table restores it;
* `exists_mergedTable_iff`: reading `NOASSERTION` as unknown (`none`), a table keyed by URL whose
  supplier refines every known supplier exists exactly when packages with the same URL agree on
  name and version and on every supplier they both assert. The extract satisfies this weak
  dependency (`commonsCodec_weakFD`). This is the restoring axiom of the paper's Section 5.2.4 with
  values in a flat partial order instead of a set.
-/

@[expose] public section

namespace PaviotBridges.SBOM

/-- **Restoring with unknown values.** Attributes `nv` and partially known suppliers `sup` come
from a table keyed injectively by package URL, with every entry used and with a supplier that
agrees with every asserted supplier, exactly when packages with the same URL have the same name
and version and never assert two different suppliers. -/
theorem exists_mergedTable_iff {P : Type} (purl : P → String) (nv : P → String × String)
    (sup : P → Option String) :
    (∃ (C : Type) (key : P → C) (url : C → String) (attr : C → String × String)
        (csup : C → Option String),
        Function.Injective url ∧ Function.Surjective key ∧ (∀ p, url (key p) = purl p) ∧
        (∀ p, attr (key p) = nv p) ∧ ∀ p s, sup p = some s → csup (key p) = some s) ↔
      ∀ p q, purl p = purl q → nv p = nv q ∧ ∀ s t, sup p = some s → sup q = some t → s = t := by
  constructor
  · rintro ⟨C, key, url, attr, csup, hinj, -, hu, ha, hs⟩ p q hpq
    have hk : key p = key q := hinj ((hu p).trans (hpq.trans (hu q).symm))
    refine ⟨by rw [← ha, ← ha, hk], fun s t hp hq ↦ ?_⟩
    have h1 := hs p s hp
    rw [hk, hs q t hq] at h1
    exact (Option.some_injective _ h1).symm
  · intro h
    refine ⟨Set.range purl, fun p ↦ ⟨purl p, p, rfl⟩, Subtype.val, fun c ↦ nv c.2.choose,
      fun c ↦ if hc : ∃ q, purl q = c.1 ∧ (sup q).isSome then sup hc.choose else none,
      Subtype.val_injective, fun ⟨_, p, hp⟩ ↦ ⟨p, Subtype.ext hp⟩, fun _ ↦ rfl, fun p ↦ ?_,
      fun p s hs ↦ ?_⟩
    · exact (h _ _ (Exists.choose_spec (p := fun q ↦ purl q = purl p) ⟨p, rfl⟩)).1
    · have hc : ∃ q, purl q = purl p ∧ (sup q).isSome := ⟨p, rfl, by simp [hs]⟩
      show (if hc : ∃ q, purl q = purl p ∧ (sup q).isSome then sup hc.choose else none) = some s
      rw [dite_eq_left hc]
      obtain ⟨hq1, hq2⟩ := hc.choose_spec
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hq2
      rw [ht, (h _ _ hq1).2 t s ht hs]

/-- The two `commons-codec 1.17.1` packages of the Keycloak 26.0.7 SPDX file. -/
def commonsCodec : SpdxDoc where
  Pkg := Bool
  name _ := "commons-codec"
  version _ := "1.17.1"
  supplier b := if b then "Organization: The Apache Software Foundation" else "NOASSERTION"
  purl _ := "pkg:maven/commons-codec/commons-codec@1.17.1"
  dependsOn _ _ := False

/-- The extract violates the strict package-URL dependency. -/
theorem commonsCodec_not_purlFD : ¬ commonsCodec.PurlFD := by
  intro h
  have := (h true false rfl).2.2
  simp [commonsCodec] at this

/-- The suppliers of the extract, with `NOASSERTION` read as unknown. -/
def commonsCodecSup (b : Bool) : Option String :=
  if b then some "Organization: The Apache Software Foundation" else none

/-- The extract satisfies the weak dependency, so a merged component table exists. -/
theorem commonsCodec_weakFD :
    ∀ p q, commonsCodec.purl p = commonsCodec.purl q →
      (commonsCodec.name p, commonsCodec.version p) =
          (commonsCodec.name q, commonsCodec.version q) ∧
        ∀ s t, commonsCodecSup p = some s → commonsCodecSup q = some t → s = t := by
  intro p q _
  refine ⟨rfl, fun s t hs ht ↦ ?_⟩
  cases p <;> cases q <;> simp_all [commonsCodecSup]

end PaviotBridges.SBOM
