# Three equal areas in the triangle and the hexagon: the numerical inequalities, checked in Lean 4

**Author:** Tyler Satchel Orden, independent researcher, Los Angeles; ORCID 0009-0004-9205-7422.

The preprint "Least-perimeter partitions of the equilateral triangle and of the regular hexagon into three regions of equal area" (Zenodo, https://doi.org/10.5281/zenodo.25140718) proves that, for three regions of equal area, the least total length of the interfaces is the height (sqrt 3 / 2) s in the equilateral triangle of side s, and (3 sqrt 3 / 2) s in the regular hexagon of side s. Those proofs are written proofs. This repository holds the Lean 4 proofs of the seven numerical inequalities that the written proofs use, and nothing more: the geometric steps are not formalized, and the two theorems on partitions are not proved in Lean. No `native_decide` is used, and no proof uses `sorry` (only `Challenge.lean`, the registry's statement file, has `sorry` placeholders, by design). The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

**Status.** The preprint is not peer reviewed; it was submitted to Ars Mathematica Contemporanea on 14 December 2026. Its numbers are certified by programs with exact rational arithmetic and, for the seven inequalities below, by Lean. AI referees read the written proofs; no person has refereed them or this repository.

## What is proved in Lean

In `ThreeEqualAreas/Triangle3.lean` (namespace `Triangle3`), for the triangle (Section 4 of the preprint, version 3):

- `Triangle3.tri3_caseA_core`: pi (6 sqrt 3 + 4 sqrt 6) > 54. This is the squared form of Lemma 4.4 of the preprint (m_T = 0.93859... s > h = 0.86602... s, for equal areas): the preprint proves the lemma by comparing squares, which reduces it to this inequality.
- `Triangle3.tri3_box_core`: pi sqrt 3 (1/2 + sqrt(7/20) + sqrt(3/5))^2 > 18. This is the inequality behind the worst corner (1/4, 7/20, 2/5) of the area box of Proposition 4.6 (unequal areas), in squared form.

In `ThreeEqualAreas/Hexagon3.lean` (namespace `Hexagon3`), for the hexagon (Section 5 of the preprint, version 3), with side 1, `a = sqrt 3 / 2` (one third of the area), `g x = sqrt((2 pi / 3)(x + sqrt 3 / 4))` (the bound from the 60 degree cone with the corner triangle added) and `f2 x = sqrt(4 pi x / 3)` (the bound from the 120 degree cone), the five inequalities (N1), (N2), (N3) of Lemma 5.13:

- `Hexagon3.g_lt_f2`: g(a) < f2(a), and `Hexagon3.g2_gt_f2`: f2(a) < g(2a) (together, (N1));
- `Hexagon3.g_lt_width`: g(a) < sqrt 3, and `Hexagon3.f2_gt_width`: sqrt 3 < f2(a) (together, (N2));
- `Hexagon3.mixed_case`: 3 sqrt 3 < 2 g(a) + f2(a) ((N3), the inequality with the smallest margin: 5.2035 against 5.1962).

The file also proves three helper facts, `Hexagon3.s3_lo` (1.732 < sqrt 3), `Hexagon3.s3_hi` (sqrt 3 < 1.7321) and `Hexagon3.s3_sq` (sqrt 3 * sqrt 3 = 3).

## What is NOT proved in Lean

- Theorem 1.1 and Theorem 1.2 of the preprint (the least interface lengths in the triangle and the hexagon). They are proved in writing: constant vectors attached to the connected pieces of the regions, an isoperimetric inequality in a convex cone, separation arguments that rest on the Jordan curve theorem for polygons, and, for the hexagon, a reduction to a finite list of configurations. None of this is formalized.
- The density theorem of Braides, Conti and Garroni that carries the result from polygonal partitions to sets of finite perimeter. The preprint cites it; its proof was not checked.
- That the inequalities above are the ones the geometric arguments need. That reduction is in the preprint and was read by AI referees.
- Uniqueness of the minimizers, which the preprint does not prove either.

## Build

Lean 4.35.0 (`leanprover/lean4:v4.35.0`) and Mathlib v4.35.0 (commit 56a00585 in lake-manifest.json).

```
lake exe cache get
lake build
lake env lean Axioms.lean
lake env lean --run tools/CompareStatements.lean $(cat tools/compare_names.txt)
lake env lean --run tools/ModuleAxioms.lean ThreeEqualAreas.Triangle3 ThreeEqualAreas.Hexagon3
```

`lake build` builds the libraries `ThreeEqualAreas`, `Challenge` and `Solution`; the seven `sorry` warnings come from `Challenge.lean` and are intended (it holds the statements only). The two proof files print the axioms of their main theorems while they build. On the author's machine the build took under a minute and reused an already built Mathlib v4.35.0 (`.lake/packages` is a local link to it, not committed); nothing was downloaded (`logs/build.log`).

## Files

- `ThreeEqualAreas/Triangle3.lean`, `ThreeEqualAreas/Hexagon3.lean`: the two Lean files of the Zenodo record, with one change each (below). `ThreeEqualAreas.lean` imports both.
- Registry files: `Challenge.lean` (the three definitions and the seven statements with `sorry`; imports only Mathlib), `Solution.lean` (imports `ThreeEqualAreas`; adds no declaration), `comparator-three-equal-areas.json` (the seven compared theorems and the three permitted axioms), `formalization.yaml` (registry metadata, v0.4), `LICENSE` (MIT).
- `Axioms.lean` (prints the axioms of the seven theorems); `tools/CompareStatements.lean` (a local stand-in for Comparator: checks that each compared theorem has the same type in `Challenge` and `Solution`, that every constant behind it is identical in both, and that its proof uses only the three permitted axioms; it does not replay proofs through a kernel), `tools/compare_names.txt`; `tools/ModuleAxioms.lean` (prints, for every theorem declared in a module, the axioms that Lean's `collectAxioms` finds).
- `logs/`: the build log and the log of every check below.

## Changes from the files of the Zenodo record

The two Lean files are those of version 3 of the Zenodo record (file `programs_and_lean.zip`, folders `lean_triangle/` and `lean_hexagon/`; the zip's MD5 checksum f6ff461fc576bf7903d5c130f64050f7 is the one Zenodo lists). The registry requires Lean's module system, so in each file the line `import Mathlib` was replaced by the module header:

```
module

public import Mathlib

@[expose] public section
```

Nothing else changed: no definition, statement, proof, comment or `#print axioms` line. The SHA-256 checksums of the files as deposited are

```
8f9c332680ead38874d5ef459be2115aae9b21a9a739d71245204a8b19eb46c0  lean_triangle/Triangle3.lean
eca2497db6b46d7b4943c8b1ca4dbd025ea4feb7965c4c4028888a92a3715fc6  lean_hexagon/Hexagon3.lean
```

The changed line is line 8 of `Triangle3.lean` and line 9 of `Hexagon3.lean` (the lines before it are the files' opening comment). In the Zenodo record these files are under CC BY 4.0; here they are also under MIT.

## Checks run on the author's machine

See `logs/` for the commands and their output: `lake build`; the axioms of the seven compared theorems (`Axioms.lean`) and of every theorem in the two files (`tools/ModuleAxioms.lean`): only `propext`, `Classical.choice` and `Quot.sound`; the statement comparison of `Challenge` with `Solution` (`RESULT: PASS`); a search of all Lean sources for `native_decide`, `sorry`, `unsafe`, `implemented_by`, `extern`, `axiom` declarations and kernel options; and two outside proof checkers shipped with the Lean 4.35.0 toolchain on this machine, con-ron and nanoda, run on the export of the seven theorems made by `leanexport`: both accepted it (as a control, nanoda with the same settings rejects the export of a `Challenge.lean` statement, whose proof is `sorry`; `logs/nanoda_negative_control.log`). `lake comparator` (the registry's checker) needs Linux and was not run locally.

## How to cite

If you use these results or files, please cite both:

- T. S. Orden, "Least-perimeter partitions of the equilateral triangle and of the regular hexagon into three regions of equal area", Zenodo, 2026. https://doi.org/10.5281/zenodo.25140718 (this link always opens the newest version; the preprint is not peer reviewed).
- T. S. Orden, three-equal-areas-lean (Lean 4 proofs of the numerical inequalities), https://github.com/Tyorden/three-equal-areas-lean .

A machine-readable form is in `CITATION.cff`.

## Use of AI

Claude (Anthropic), a large language model, assisted this work under my direction: Claude agents found and wrote the proofs, and separate Claude agents checked them; I take full responsibility for the result.

## License

MIT for everything in this repository.
