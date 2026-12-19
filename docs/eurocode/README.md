# Eurocodes: a BIM ↔ analytical bridge for steel members

Issue #1. The bridge method of arXiv:2612.25357v1 (Paviot, Fortineau, Lamouri) carried from
lifecycle bills of materials to structural engineering, with the Eurocodes as the standard.

## The two views

| View | Typical source | Lean |
|---|---|---|
| BIM: physical members, profile name, grade name, structural flag, properties written on each member | a Revit model exported to IFC | `BimModel` |
| Analytical: bars pointing to a section table (area) and a material table (`f_y`, `E`), names as keys | a structural analysis model (e.g. Robot) | `AnalyticalModel` |

Flattening (`AnalyticalModel.flatten`) writes the section and material properties on each bar.
This is the paper's Part–Material example (Section 5) twice: grade ↦ (`f_y`, `E`) and
profile ↦ `A`.

## Status

| Statement | Lean (`PaviotBridges.Hua.Eurocode`) | Status |
|---|---|---|
| Flattening satisfies both functional dependencies | `AnalyticalModel.gradeFD_flatten`, `AnalyticalModel.profileFD_flatten` | proved |
| Tables exist iff grade determines `f_y`, `E` and profile determines `A` (restoring axiom, §5.2.4 of the paper) | `BimModel.exists_tables_iff` | proved |
| Non-structural members have no analytical counterpart | `BimModel.not_surjective_structural`, `twoMemberBim_not_surjective`, `not_exists_flatten_twoMemberBim` | proved |
| EN 1990 §6.4, `E_d ≤ R_d` | `UlsHolds` | definition |
| EN 1993-1-1 §6.2.3, tension, `N_t,Rd = A f_y / γ_M0`, ratio form | `tensionResistance`, `TensionCheck`, `tensionCheck_iff_ratio` | proved |
| EN 1993-1-1 §6.2.4, compression, classes 1–3 | `compressionResistance` | definition |
| Larger `A` or `f_y`, or smaller `N_Ed`, keeps the check | `tensionCheck_mono`, `tensionCheck_of_le` | proved |
| Property transfer analytical ↔ BIM | `bimTensionCheck_flatten`, `BimModel.bimTensionCheck_congr` | proved |
| Numerical example: 2000 mm², S355, `γ_M0 = 1`: 600 kN passes, 800 kN fails | `example_passes`, `example_fails`, `twoMemberBim_beam_passes` | proved |

The clauses are cited by number and restated in our own words. The Eurocode texts are
copyrighted (CEN; AFNOR in France) and nothing of them is reproduced.

## A concrete example: a steel portal frame

`PaviotBridges/Hua/Eurocode/PortalFrame.lean`: two columns and a beam, IPE 300 in S355, and a
cladding panel. Nominal data, cited by name: the IPE 300 area `A = 5381` mm² from public section
catalogues, `f_y = 355` N/mm² for thicknesses up to 40 mm (EN 10025-2), `E = 210000` N/mm²
(EN 1993-1-1 §3.2.6).

| Statement | Lean (`PaviotBridges.Hua.Eurocode.PortalFrame`) |
|---|---|
| Both functional dependencies hold | `portalBim_gradeFD`, `portalBim_profileFD` |
| Section and material tables exist | `portalBim_exists_tables` |
| Each bar is a structural BIM member with the same properties | `portalAnalytical_flatten_eq` |
| The cladding panel is the obstruction | `portalBim_not_surjective_structural` |
| Column, §6.2.4, `γ_M0 = 1.0`: 1200 kN passes (`A f_y` ≈ 1910 kN), 2000 kN fails | `column_compression_passes`, `column_compression_fails`, `column_compression_passes_bim` |
| Beam, §6.2.3, `γ_M0 = 1.0`: 1500 kN in tension passes, in both views | `beam_tension_passes`, `beam_tension_passes_bim` |

Buckling (§6.3) is not checked: the column checks are cross-section checks only, and buckling
would govern a real column of this frame.

## Not covered

- Net-section resistance at bolt holes (§6.2.3, the second resistance) and bending, shear and
  their interaction (§6.2.5–6.2.10).
- Buckling (§6.3) and cross-section classification (§5.5); the compression resistance is stated
  for classes 1 to 3 without checking the class.
- National annexes. `γ_M0` is a parameter with `0 < γ_M0`; the value an annex fixes is not built
  in.
- Load combinations of EN 1990 (§6.4.3) that produce `N_Ed`.
- Autodesk software. No Revit, IFC or Robot integration was built or tested. An IFC export would
  feed `BimModel`: members (`IfcBeam`, `IfcColumn`, `IfcMember`), their profile and material
  names, the load-bearing property, and section and material values from property sets. A Robot
  model would feed `AnalyticalModel`: bars, the section and material tables. The theorems say what
  a translation between the two must preserve and when it can exist.
