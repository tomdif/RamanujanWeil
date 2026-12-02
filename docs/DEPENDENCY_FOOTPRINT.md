# Dependency footprint (2026-12-01)

Which parts of the external libraries the unconditional results actually use.

## Method

[`scripts/audit/DepScan.lean`](../scripts/audit/DepScan.lean) walks the constant dependency closure of

* `RamanujanWeil.Arith.TFinal.deligneBound` (`τ(p)² ≤ 4 p¹¹` for every prime `p`), and
* `RamanujanWeil.TauPort.abs_tau_le_divisors_uncond` (`|τ(n)| ≤ d(n) n^{11/2}` for every `n`),

through `ConstantInfo.getUsedConstantsAsSet`, and counts the reached constants per module.
The closure has **384,048 constants in 17,365 modules**. The per-module counts are in
[verification/dependency_footprint_2026_12_01.txt](verification/dependency_footprint_2026_12_01.txt).

Constant counts include compiler-generated auxiliaries (equation lemmas, `match_`/`proof_`
helpers, instances), so they overstate the number of hand-written declarations. The line counts
below are whole-file lines of every module that contributes at least one constant, so they
overstate the lines actually used.

## By package

| Package | Constants used | Modules touched | Lines in those modules |
|---|---:|---:|---:|
| AxiomMath/Stacks (`StacksFrontier`) | 203,603 | 12,283 of 20,931 | ≈ 3.74 M |
| AxiomMath/Stacks (`StacksCore`) | 1,131 | 88 of 446 | ≈ 14 k |
| AxiomMath/Weil | 241 | 18 of 36 | ≈ 5.4 k |
| Mathlib | 161,874 | 4,413 | — |
| Lean core (`Init`, `Std`) | 8,438 | 149 | — |
| Batteries, Aesop | 229 | 14 | — |
| **This repository** (`RamanujanWeil`) | **8,532** | **400** | — |

## Largest Stacks areas used

| Area (`StacksFrontier.…`) | Constants | Modules |
|---|---:|---:|
| AlgebraicGeometry.EtaleCohomology (Weil II, trace formula, ℓ-adic sheaves) | 34,618 | 2,279 |
| CategoryTheory.Sites | 11,635 | 662 |
| Algebra.Category (module categories, sheaves of modules) | 10,582 | 479 |
| Topology.Sheaves | 9,266 | 483 |
| Algebra.Homology | 7,624 | 300 |
| Algebra.DifferentialGraded | 5,405 | 172 |
| AlgebraicGeometry.Duality | 3,993 | 225 |
| RingTheory.Dualizing | 3,804 | 130 |
| AlgebraicGeometry.Descent | 3,394 | 196 |
| AlgebraicGeometry.Morphisms | 3,373 | 391 |
| AlgebraicGeometry.FundamentalGroup | 3,104 | 190 |
| AlgebraicGeometry.FormalGeometry | 2,783 | 149 |
| AlgebraicGeometry.Perfect | 2,618 | 148 |
| AlgebraicGeometry.Flatness | 2,291 | 152 |
| AlgebraicGeometry.Divisors | 2,228 | 201 |
| AlgebraicGeometry.Variety | 2,168 | 198 |
| AlgebraicGeometry.Picard / PicardScheme | 3,470 | 219 |
| AlgebraicGeometry.Chow | 1,677 | 177 |

## Conclusion

The proof is complete and checked (full `lake build`, standard axioms only), but it is **not
independent of AxiomMath's libraries**: it uses about 205,000 Stacks constants and 241 Weil
constants as proved foundations, in the same way it uses Mathlib. Nothing from those libraries
has been re-proved here.

* **AxiomMath/Weil** is small. Replacing it means proving Hasse's bound directly. A Mathlib-only
  Manin proof exists for odd characteristic (cslib-frontier PR #4071).
* **AxiomMath/Stacks** is about 60% of a 6.3 M-line library and is not realistic to recreate.
  The only partial alternative known is the Mathlib-only Weil II in
  formal-arithmetic-geometry/weil-conjectures (Lean v4.35), which could at most replace the
  étale-cohomology slice. No alternative exists for Jacobians and Picard schemes.
