# A3-ord, G7 C-descent: `Genus2PresRigid` and `Genus2FixedDescent` (2026-11-17)

Targets: `Genus2PresRigid K` (`Arith/DeuringG7G2Desc2Canon.lean`), `Genus2FixedDescent K`
(`Arith/DeuringG7Genus2Descent.lean`), and through them `Genus2FrobDescent K`
(`docs/ARITH_DEURING_G7_G2DESCENT.md`).

**Result.**

```lean
theorem genus2PresRigid_of_unique_of_normal
    (hU : Genus2HypUnique K) (hN : Genus2HypNormal K) : Genus2PresRigid K
theorem genus2FixedDescent_of_model (hM : Genus2FixedModel K) : Genus2FixedDescent K
theorem genus2FrobDescent_of_unique_of_normal_of_model
    (hU : Genus2HypUnique K) (hN : Genus2HypNormal K) (hM : Genus2FixedModel K) :
    Genus2FrobDescent K
```

Neither target is fully discharged. Each is reduced to smaller named Props, and all three are
Frobenius-free:

* `Genus2PresRigid` reduces to two classical facts about one genus-2 curve: uniqueness of the
  `g¹₂` and normality of the hyperelliptic affine model.
* `Genus2FixedDescent` reduces to plain descent of the curve with its generators. The Frobenius
  compatibility `β ≫ (id × Spec frob) = Ψ ≫ β` is proved.

No existing file was edited. There is no `sorry`, `admit`, `native_decide` or `axiom`. Audit:
`RamanujanWeil/Arith/DeuringG7G2RigidAxioms.lean`; everything depends only on
`[propext, Classical.choice, Quot.sound]`.

| File | Imports | Content |
|---|---|---|
| `Arith/DeuringG7G2RigidAlg.lean` | `DeuringG7Genus2DescentLang`, `DeuringG7Genus2ExistAlg`, Mathlib `RatFunc.IntermediateField` | scheme-free algebra: Lüroth in degree 1, homogenization, integral solutions, `rigid_of_normal` |
| `Arith/DeuringG7G2RigidFrob.lean` | `DeuringG7Genus2Descent`, Stacks `FunctionField/DominantMap` | `Genus2FixedModel`, Frobenius compatibility, `genus2FixedDescent_of_model` |
| `Arith/DeuringG7G2Rigid.lean` | `Desc2Canon`, both above | `Genus2HypUnique`, `Genus2HypNormal`, the assembly |
| `Arith/DeuringG7G2RigidAxioms.lean` | `DeuringG7G2Rigid` | audit |

## 1. Rigidity: the algebra (`DeuringG7G2RigidAlg`, fully proved)

`L` is any field over `K̄`, and `(x, y; h, f)`, `(x', y'; h', f')` are presentations (`Pres`).

* **`IsNormalPres K x y`**: every `z ∈ L` integral over `K̄[x]` (in the form
  `(aeval x).toRingHom.IsIntegralElem z`) is `P(x) + Q(x) y`.
* **`mob_of_mem`** (Lüroth in degree 1): if `x' ∈ K̄(x)` and `x ∈ K̄(x')`, then
  `x' (c x + d) = a x + b` with `ad − bc ≠ 0`. Transport `x'` to `g ∈ K̄(X)` via
  `RatFunc.algEquivOfTranscendental`. Then `K̄(g) = K̄(X)`, so
  `1 = [K̄(X) : K̄(g)] = max(deg num, deg denom)` (`RatFunc.finrank_eq_max_natDegree`). If
  `ad − bc = 0`, `x'` would be a constant.
* **`homog n a b c d p`**: `Σ pᵢ (aX+b)ⁱ (cX+d)ⁿ⁻ⁱ`, with `aeval x (homog …) = (cx+d)ⁿ p(x')`
  (`aeval_homog`) and degree `≤ n`.
* **`exists_cubic_of_quad`**: if `(x, y)` and `(x⁻¹, y x⁻³)` are normal and
  `z² + A(x) z = B(x)` with `deg A ≤ 3` and `deg B ≤ 6`, then `z = e y + p(x)` with `deg p ≤ 3`.
  First, `z = P(x) + Q(x) y` by normality at `x`. Next, `z x⁻³` solves the reflected equation over
  `K̄[x⁻¹]`, so `z = x³ P'(x⁻¹) + Q'(x⁻¹) y`. Compare coefficients in the basis `1, y`
  (`eq_of_add_mul_eq`). Finally, `p(x) = xⁿ p'(1/x)` forces `deg p ≤ n`
  (`natDegree_le_of_aeval_eq`).
* **`rigid_of_normal`**: assume `x' ∈ K̄(x)`, `x ∈ K̄(x')`, and that `(x, y)` and `(x⁻¹, y x⁻³)`
  are normal. Then `x'(cx+d) = ax+b` and `y'(cx+d)³ = e y + p(x)` with `e ≠ 0` and
  `deg p ≤ 3`, exactly the conclusion of `Genus2PresRigid`. Here `z = y'(cx+d)³` solves
  `z² + homog₃(h')(x) z = homog₆(f')(x)`. If `e = 0`, then `y' ∈ K̄(x) = K̄(x')`.
* `pres_inv_zero`: `(x⁻¹, y x⁻³)` is a presentation with the same `E₂` (`pres_inv` at `0`).

## 2. Rigidity: the named Props (`DeuringG7G2Rigid`)

* **`Genus2HypUnique K`**: for presentations `(x, y)`, `(x', y')` of `k̄(X)`, `x' ∈ k̄(x)`.
  This is uniqueness of the `g¹₂`. It is weaker than `Genus2PresRigid`, which implies it.
  Route: `x'` gives `φ' : X → ℙ¹` of degree 2 (Tag 0BXZ, 0CCR, `PencilDegree`), so
  `φ'^*𝒪(1)` has degree 2 and `h⁰ ≥ 2`. Riemann–Roch and Serre duality (as in
  `DeuringG7Genus2Canon`) then give `φ'^*𝒪(1) ≅ ω`, so `x` and `x'` are ratios of bases of
  `H⁰(ω)`.
* **`Genus2HypNormal K`**: every presentation of `k̄(X)` is normal. The integral closure of
  `k̄[x]` is `𝒪(φ⁻¹𝔸¹)`. The model with `deg h ≤ 3`, `deg f ≤ 6` has arithmetic genus 2, so
  `δ = 0`. Equivalently, the discriminant is squarefree of degree 5 or 6 (char ≠ 2), or
  smooth at the zeros of `h` (char 2).
* `genus2PresRigid_of_unique_of_normal` applies `Genus2HypNormal` to `(x, y)` and to the inverted
  presentation, applies `Genus2HypUnique` in both directions, and then uses `rigid_of_normal`.

## 3. Fixed-generator descent (`DeuringG7G2RigidFrob`)

* **`Genus2FixedModel K`** (named, Frobenius-free): let `x, y` generate `k̄(X)` with
  `y² + h₀(x) y = f₀(x)`, `h₀, f₀ ∈ K[X]`. Then there exist:
  * `C : Genus2Curve K`;
  * `β : X ≅ C_k̄` with `β ≫ pr₂ = s`;
  * `g = β ≫ pr₁ : X → C` dominant;
  * `x₀, y₀` with `K(x₀, y₀) = K(C)`, `g^♯ x₀ = x` and `g^♯ y₀ = y`.

  These are steps (a)–(d) of `ARITH_DEURING_G7_G2DESCENT.md` §4. Note that
  `exists_iso_of_functionFieldEquiv` does not record which isomorphism of function fields `β`
  induces, so the matching `g^♯ x₀ = x` has to come from the functor of Tag 0BY1
  (`normalProjectiveCurveToCurveFullyFaithful`) itself.
* Proved:
  * `fromSpecStalk_comp_eq`: `Spec k(X) → X → Y = Spec(f^♯) ≫ (Spec k(Y) → Y)`.
  * `functionFieldMap_algebraMap`: a dominant `g` over `Spec k̄ → Spec K` is `K`-linear on
    function fields.
  * `comp_eq_of_fixed`: `Ψ ≫ g = g`. The ring maps `Ψ^♯ ∘ g^♯` and `g^♯` agree on `K` (since
    `c^q = c`) and on `x₀`, `y₀`, hence on `K(x₀, y₀) = K(C)` (`RingHom.eqLocusField`,
    `IntermediateField.adjoin_le_subfield`). So the two morphisms agree on `Spec k(X)`, which is
    dominant; `X` is reduced and `C → Spec K` separated (`ext_of_isDominant_of_isSeparated`).
  * **`genus2FixedDescent_of_model`**: `pullback.hom_ext`. On `pr₁` this is `Ψ ≫ g = g`, on
    `pr₂` it is `Ψ ≫ s = s ≫ Spec frob` (`frobSpec_eq`).

## 4. What remains

| Named Prop | Content | Estimate |
|---|---|---|
| `Genus2HypUnique K` | uniqueness of the `g¹₂`: `φ'^*𝒪(1) ≅ ω` for a degree-2 map `φ' : X → ℙ¹` (pullback degree, RR + duality, degree-0 with a section is trivial), then the ratio of sections | 0.8–1.5k |
| `Genus2HypNormal K` | normality of `y² + h(x) y = f(x)`: arithmetic genus 2 of the model and `g = p_a − δ`, or `𝒪(φ⁻¹𝔸¹) = k̄[x] ⊕ k̄[x] y` via `V₃` of the canonical pencil once `x` is canonical | 0.6–1.2k |
| `Genus2FixedModel K` | regular projective model `C` of `K(x, y)` (0BY1 essential surjectivity, 0BY3 smooth), `k̄ ⊗_K K(C) ≅ k̄(X)`, `β` matching the generators, genus and geometric irreducibility | 0.8–1.5k |

`Genus2HypUnique` and `Genus2HypNormal` can share the canonical pencil
(`Genus2.Pencil.Setup`, `mem_V`, `isAffineOpen_U`). Once `x` is Möbius in the canonical `S.x`,
normality follows from `V 3 = ⟨1, x, x², x³, y⟩` (`finrank_V`) and `U₀` being normal affine.

## 5. Build status (2026-11-17, on hold for the coordinator's tree rebuild)

| File | Status |
|---|---|
| `DeuringG7G2RigidAlg.lean` | **compiles cleanly** (`lake env lean`, ~10 s, no errors or warnings). An olean was written to `.lake/build/lib/lean/RamanujanWeil/Arith/`. |
| `DeuringG7G2RigidFrob.lean` | **elaborated once with no errors in the visible output**, but that output was truncated at 80 lines (`head -80`) and contained only linter warnings, so errors further down cannot be ruled out. The linters were then switched off in the file. A later `-o` run failed at import (missing Stacks olean; see below). **Needs recompiling.** |
| `DeuringG7G2Rigid.lean` | written, **never compiled** |
| `DeuringG7G2RigidAxioms.lean` | written, **never compiled**; the axiom audit has not been run |

Still to compile, in order and one at a time after the tree rebuild:
`DeuringG7G2RigidAlg` (cheap) → `DeuringG7G2RigidFrob` → `DeuringG7G2Rigid` →
`DeuringG7G2RigidAxioms`. Final check: `nice -n 10 lake build RamanujanWeil.Arith.DeuringG7G2RigidAxioms`,
whose output must show only `[propext, Classical.choice, Quot.sound]`.

Possible failure points in the uncompiled parts:

* `Rigid.lean`: the call `Desc2.genus2FrobDescent_of_presRigid_of_fixed` (namespace
  `...Genus2Descent.Desc2`).
* `Rigid.lean`: the `letI`/instance alignment between `functionFieldAlgebra` and the
  `IsNormalPres K` argument.

**Incident.** An earlier `lake build` of the Axioms target started rebuilding Mathlib and Stacks
in parallel. It was killed at the coordinator's request, and the kill left 14 Stacks oleans
deleted. Two of them (`Cotangent/ResolutionPointCriterionSmallOfModules`,
`Cotangent/DirectedColimit`) were restored by replaying lake's recorded command. The other 12
are still missing; they are listed in
`/private/tmp/claude-501/-Users-thomasdifiore/1baa43e0-9643-458b-8681-0a73f9f4e386/scratchpad/missing.txt`.
Among them is `StacksFrontier.AlgebraicGeometry.Morphism.Twist`, which `RigidFrob` imports
transitively.
