# RamanujanWeil

[![Repository checks](https://github.com/tomdif/RamanujanWeil/actions/workflows/repository-checks.yml/badge.svg)](https://github.com/tomdif/RamanujanWeil/actions/workflows/repository-checks.yml)

Lean 4 developments toward **Deligne’s bound for Ramanujan’s τ**:

```text
τ(p)² ≤ 4p¹¹    for every prime p.
```

**The bound is proved.** As of 2026-12-01 the headline theorem is unconditional:

```lean
theorem RamanujanWeil.Arith.TFinal.deligneBound : RamanujanTau.DeligneBound
-- DeligneBound.bound : ∀ p, p.Prime → τ p ^ 2 ≤ 4 * p ^ 11
```

**Every `n`:** the full Ramanujan–Petersson bound for Δ is also proved:

```lean
theorem RamanujanWeil.TauPort.abs_tau_le_divisors_uncond (n : ℕ) :
    |(τ n : ℝ)| ≤ (n.divisors.card : ℝ) * (n : ℝ) ^ (11 / 2 : ℝ)
theorem RamanujanWeil.TauPort.abs_tau_le_rpow_uncond {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, 1 ≤ C ∧ ∀ n, |(τ n : ℝ)| ≤ C * (n : ℝ) ^ (11 / 2 + δ)
```

These are in [`TauPort/RamanujanPetersson.lean`](RamanujanWeil/TauPort/RamanujanPetersson.lean) and
also use only the standard axioms. They combine the prime bound below with the Hecke theory of τ:
Mordell multiplicativity and the Hecke recurrence at prime powers. That theory is ported from
RamanujanLean into [`TauPort/`](RamanujanWeil/TauPort) (113 files for this step; 785 in all after the port below). Statements are unchanged,
apart from `Finsupp.single` → `AddMonoidAlgebra.single` in Laurent-polynomial lemmas, which
Mathlib's new `AddMonoidAlgebra` structure requires.

**Consequences of Deligne's bound, unconditionally (2026-12-03).** RamanujanLean proves a number of
analytic results about Δ under the hypothesis `[RamanujanTau.DeligneBound]`. Their modules are now
ported into [`TauPort/`](RamanujanWeil/TauPort) (672 further files), and
[`TauPort/DeligneConsequences.lean`](RamanujanWeil/TauPort/DeligneConsequences.lean) discharges the
hypothesis with `TFinal.deligneBound`. Each theorem below has the same statement as its conditional
source, and `#print axioms` gives only the three standard axioms
([audit](RamanujanWeil/TauPort/DeligneConsequencesAxioms.lean),
[record](docs/verification/deligne_consequences_2026_12_03.json)):

| Result | Theorem |
|---|---|
| Hafner's theorem for Δ: a positive proportion of the nontrivial zeros of L(Δ,s) lie on Re s = 6 | `RamanujanTau.HafnerFinal.tauL_positive_proportion_uncond` |
| Prime number theorem for τ: Σ_{p<N} τ(p) log p = o(N^{13/2}) | `RamanujanTau.WienerIkehara.tau_PNT_tau_uncond`, `tau_PNT_uncond`, `EigenformEdge.tau_PNT_recovered_uncond` |
| τ(p) > 0 and τ(p) < 0 for infinitely many primes | `RamanujanTau.TauPNT.tau_prime_sign_changes_uncond` |
| Each sign of τ(p) carries at least N/12 of the logarithmic prime mass below N | `RamanujanTau.TauSignsQuant.tau_{pos,neg}_{mass,count}_uncond` |
| Σ_{n≤x} τ(n) ≪ x^{35/6+ε}; pointwise truncated Voronoi; short sums | `RamanujanTau.VoronoiPointwise.tau_partial_sum_35_6_uncond`, `tau_voronoi_pointwise_uncond`, `short_uncond` |
| Selberg's coefficients of L(Δ,s)^{−1/2}: \|α(n)\| ≤ 1 and Σ_{n≤N} α(n)²/n ≍ (log N)^{1/4} | `RamanujanTau.SelbergCoeffs.abs_alpha_le_one_uncond`, `SelbergCoeffs3.selberg_two_sided_uncond` |
| Hafner's mollified second moment, θ ≤ 1/81600 | `RamanujanTau.QFProof5.mv2_uncond` |

The port changed proofs only, to adapt them to Lean v4.34 and Mathlib `16edf57`, with one exception:
Mathlib no longer has a `StrongFEPair` structure. The two definitions `heckePair` (in
`HeckeL/Basic` and `HeckeConvexGeneral/Hecke`) are now typed `WeakFEPair ℂ`, with a separate lemma
`heckePair_isStrongFEPair`; their fields and every theorem statement are unchanged.

The prime bound is in [`TFinal_Deligne.lean`](RamanujanWeil/Arith/TFinal_Deligne.lean), and `#print axioms` gives
only `propext`, `Classical.choice` and `Quot.sound`. τ is the computable coefficient of
`Δ = q ∏ (1 − qᵏ)²⁴` from [Tau.lean](RamanujanWeil/Tau.lean), checked against τ(2) = −24,
τ(3) = 252 and τ(5) = 4830 by kernel `decide`. No `sorry`, `native_decide`, or new axiom
declarations are used.

**[Θ-stack ledger](docs/THETA_STATUS.md) · [Finish plan and log](docs/DELIGNE_FINISH_PLAN.md) ·
[Verification 2026-12-01](docs/verification/deligne_2026_12_01.json) ·
[Dependency footprint](docs/DEPENDENCY_FOOTPRINT.md) · [Weil bridge](docs/WEIL_BRIDGE.md) ·
[Arithmetic route](docs/ARITH_ROUTE.md)**

## The proof route

The proof follows the **Ihara–Birch and Deuring** route and depends on two AxiomMath libraries:

* **[AxiomMath/Stacks](https://github.com/AxiomMath/Stacks)** supplies:
  * the ℓ-adic machinery of the Ihara endgame: **Deligne's Weil II weight bound** for lisse
    sheaves, proved along Laumon's Fourier-transform route
    (`StacksFrontier/.../EtaleCohomology/Trace/WeilII*`), and the Grothendieck–Lefschetz trace
    formula. Both are applied to symmetric powers of `R¹` of the universal Weierstrass family
    ([WeilPackage](RamanujanWeil/Ihara/WeilPackage.lean),
    [FinalApprox](RamanujanWeil/Ihara/FinalApprox.lean));
  * all the algebraic geometry: Jacobians and Picard schemes, intersection numbers on surfaces,
    duality, normalization and genus, abelian varieties, the cube theorem and `[n]^*`.
* **[AxiomMath/Weil](https://github.com/AxiomMath/Weil)** supplies the Riemann hypothesis over
  finite fields (`Weil.satisfiesWeilEstimate`), applied to `H¹` of elliptic curves for Hasse's
  bound ([CurveH1](RamanujanWeil/Ihara/CurveH1.lean),
  [HasseAll](RamanujanWeil/Ihara/HasseAll.lean)).

These libraries are used as proved foundations, not re-proved here. The constant-level
[dependency footprint](docs/DEPENDENCY_FOOTPRINT.md) of `deligneBound` and the all-`n` bound is
about 205,000 Stacks constants (12,371 modules), 241 Weil constants (18 modules), 162,000 Mathlib
constants, and 8,532 constants of this repository (400 modules).

What is new here is the comparison of traces. Weil II gives an exponential-sum identity for point
counts of the Weierstrass family. Ihara–Birch, the Eichler–Selberg trace formula and Deuring's
count of curves by trace turn this into a bound on `τ(p)`. The per-trace multiplicity bound that
Deuring's count needs is proved through genus-2 Jacobians and theta curves on abelian surfaces.

1. **Geometric estimate, Eichler–Selberg and Kronecker–Hurwitz**: these reduce the bound to a
   per-class Deuring multiplicity count over `GF(p, n)` (earlier milestones; see
   [Deuring assembly](docs/ARITH_DEURING_FINAL.md)).
2. **Principal finiteness**: this follows from the level-quotient interface
   ([`TIface3_LevelProof.deligneBound_of_lvl`](RamanujanWeil/Arith/TIface3_LevelProof.lean)).
   Level descent, Frobenius stability, the geometric divisor bridge (D-geom) and genus-2
   Frobenius descent are proved there. Two Props remain at that point:
   * `ThetaDichotomyLvl`. On the level quotient `B = (J × J′)/Γₙ` with its level polarization `L`,
     the zero scheme of a nonzero section of `L` is either a smooth genus-2 theta curve, or
     `B ≅ C₁ × C₂` for elliptic curves `Cᵢ`. Proved by leaves A1–A5, P1–P3, N1–N3, G1–G4, H1–H7,
     R1–R3 and T, using intersection theory on abelian surfaces, Serre duality (0FVV), genus
     bounds through normalization (0CE4), and the dimension-1 group-scheme exclusion.
   * `ThetaAlbaneseLvl`. A ψ-stable theta curve has `(B, π_B)` as its Jacobian with Frobenius
     `F_Ψ`. Proved by leaves A1–A19:
     * the Mumford-class map `φ_B : B → J` is a homomorphism;
     * the Riemann identity `φ_B ∘ u = −aj`, from the difference-map divisor (A10), uses the
       `[2]`-pullback degree trick and the fact that a genus-2 curve is not a group;
     * `φ_B` is birational and surjective, hence an isomorphism.
3. **Assembly**: [`TFinal_Deligne.lean`](RamanujanWeil/Arith/TFinal_Deligne.lean) proves both
   Props at every `GF(p, n)` and applies `deligneBound_of_lvl`.

The second route, a geometric realization (`deligneBound_of_realization`, which applies the
Weil estimate to a Frobenius-stable 2-dimensional subspace of degree-11 cohomology with trace
`τ(p)`), remains a conditional reduction. It is not needed.

**Relation to AxiomMath/RamanujanPetersson.**
[RamanujanPetersson](https://github.com/AxiomMath/RamanujanPetersson) proves the full
Ramanujan–Petersson conjecture, also from Weil II on symmetric powers over the modular curve.
This repository does not import it. Its trace comparison differs (Ihara–Birch, Eichler–Selberg,
and Deuring counts made exact through theta/Jacobian finiteness), but the étale-cohomological
input, Weil II and the trace formula, is the same AxiomMath formalization. The two proofs are
independent only above that shared foundation.

**Alternative foundations.** As of 2026-12-01:
* [formal-arithmetic-geometry/weil-conjectures](https://github.com/formal-arithmetic-geometry/weil-conjectures)
  is an independent Mathlib-only formalization of the Weil conjectures, including Weil II via
  Laumon–Katz, on Lean v4.35.
* [cslib-frontier](https://github.com/cslib-community/cslib-frontier) and
  [TauCeti](https://github.com/TauCetiProject/TauCeti) have independent proofs of Hasse's bound.

No independent library provides the Jacobian, Picard and abelian-surface theory used here.

## Status history

The dated milestone documents in [`docs/`](docs/) record the development history, including
the 2026-11-11 frontier (`PicClassBridgeAll`, `LevelSectionDescent`, `ThetaJacobianModel`,
`Genus2FrobDescent`). Each of those inputs is now discharged on the level-quotient route. The
47 Θ-stack leaves, the files that prove them, and their verification are listed in
[THETA_STATUS.md](docs/THETA_STATUS.md).

## Build and audit

With `elan` installed:

```sh
git clone https://github.com/tomdif/RamanujanWeil.git
cd RamanujanWeil
lake exe cache get
python3 scripts/verify_lean.py
python3 scripts/check_repository.py
```

**Local Stacks patch (required).** At the pinned Stacks commit,
`StacksFrontier/AlgebraicGeometry/Duality/FundamentalClassDeterminant.lean` does not elaborate
under this Mathlib. Apply the three-line, elaboration-only fix described in
[docs/stacks_patches](docs/stacks_patches/README.md) to `.lake/packages/Stacks` before building.
It passes `descOfSurjective`'s codomain `Z` explicitly and changes no statement. The fix has
not been sent upstream yet.

The pinned toolchain is Lean `v4.34.0-rc2`. The
[manifest](lake-manifest.json) fixes AxiomMath/Weil at `27cdb20`, Stacks at
`012108f`, and Mathlib at `16edf57`. Do not update dependencies when reproducing
the recorded proof snapshot.

The import closure exceeds 25,000 build jobs. A fresh Stacks/Weil build can take
many hours and requires substantial memory and disk space. Some dependency
modules have used more than 6 GB individually. GitHub runs source and
link checks. The 2026-11-11 full build passed (30,382 jobs), and all 62 public
audit declarations used only the expected standard axioms. Source hashes and
outputs are in the [publication record](docs/verification/publication_2026_11_11.json).
The 2026-12-01 unconditional theorem was checked by per-module compilation, a staleness check
of all 394 local modules in its closure, and a fresh axiom audit. That record is
[deligne_2026_12_01.json](docs/verification/deligne_2026_12_01.json). A full `lake build
RamanujanWeil RamanujanWeil.Axioms RamanujanWeil.Arith.TFinalAxioms RamanujanWeil.TauPort.RPAxioms`
then completed with 31316/31316 jobs and no errors, and its axiom audits printed only
`propext`, `Classical.choice` and `Quot.sound`.

The verifier builds `RamanujanWeil` and `RamanujanWeil.Axioms`, then checks
62 declarations across the Weil bridge and latest reductions in one process.
It rejects unexpected axioms and saves logs under
`/tmp/ramanujan-weil-verification` (override with `--output-dir`).
To check the headline theorem alone:

```sh
lake env lean RamanujanWeil/Arith/TFinalAxioms.lean
lake env lean RamanujanWeil/TauPort/RPAxioms.lean
```

On a memory-limited machine, compile single files through `scripts/leanlock.sh`, which allows
one Lean process at a time and passes `-o/-i` through to save `.olean` files.

To inspect the earlier reductions individually:

```sh
lake env lean RamanujanWeil/Arith/DeuringG7AJHeisAxioms.lean
lake env lean RamanujanWeil/Arith/DeuringG7AmpleDescentAxioms.lean
lake env lean RamanujanWeil/Arith/DeuringG7ThetaJAxioms.lean
lake env lean RamanujanWeil/Arith/DeuringG7G2Desc2CanonAxioms.lean
```

## Relationship to RamanujanLean

[RamanujanLean](https://github.com/tomdif/RamanujanLean) uses Lean
`v4.30.0-rc2`; this package uses the newer toolchain required by Weil/Stacks.
[Tau.lean](RamanujanWeil/Tau.lean) copies its computable τ definition, keeping
the namespace and statement identical. The mathematical input is now closed: `RamanujanTau.DeligneBound` is proved here. The
repositories are still on different Lean toolchains, so the part of RamanujanLean needed for
`|τ(n)| ≤ d(n)·n^{11/2}` (Hecke theory and its q-series prerequisites) was ported into
[`TauPort/`](RamanujanWeil/TauPort). Other `[DeligneBound]` results in RamanujanLean (Voronoi,
Selberg, Hafner) are not ported.
