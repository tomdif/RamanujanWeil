# Local patches to the AxiomMath Stacks package (.lake/packages/Stacks)

These modules fail to elaborate under this repo's Mathlib pin. Each patch is minimal,
changes no statement, and the pristine upstream file is kept here as `<File>.lean.orig`.

## StacksFrontier/AlgebraicGeometry/Duality/FundamentalClassDeterminant.lean

Symptom: `determinantMap` (l.329), `determinantMap_map` (l.339), `determinantMap_unique` (l.366)
fail with "Type mismatch" (default heartbeats: `isDefEq` timeout). With the codomain `Z` of
`descOfSurjective` left as a metavariable, the elaborator unifies the expected type first and
gets stuck on `@AddCommGroup.toAddCommMonoid ?Z ?inst =?= TensorProduct.addCommMonoid`
(the `AddCommGroup Z` instance cannot be synthesized while `Z` is unknown). The instances
themselves are defeq (`rfl` checks instantly).

Fix: pass the codomain explicitly at the three use sites,
`(Z := (⋀[R]^r₁ (Module.Dual R M₁)) ⊗[R] (⋀[R]^(r₁ + r) M₀))`, to
`descOfSurjective`, `descOfSurjective_apply`, `eq_descOfSurjective`. Nothing else changed
(`diff FundamentalClassDeterminant.lean.orig ../../.lake/packages/Stacks/StacksFrontier/AlgebraicGeometry/Duality/FundamentalClassDeterminant.lean`).
