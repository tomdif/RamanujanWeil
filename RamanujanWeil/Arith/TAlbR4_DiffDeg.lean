import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.RiemannRoch
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.AutomaticProperties
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingComplex
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingSheafHom
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingSheafSmoothCurve
import StacksFrontier.AlgebraicGeometry.ModuleDescent.InvertibleInput
import StacksFrontier.AlgebraicGeometry.QuasiCoherent.AffineOfModuleCategory
import StacksFrontier.AlgebraicGeometry.CurveEulerBridge.Basic
import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper
import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
import StacksFrontier.AlgebraicGeometry.F6Rank136.SmoothIsNodal
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension
import StacksFrontier.AlgebraicGeometry.Curves.RiemannHurwitzGenus
import RamanujanWeil.Arith.C7InvEnd

/-!
# TAlbR4 — vendored Stacks 0C1A: `deg(Ω_{X/k}) = 2g − 2`

`AlgebraicGeometry.invertibleCurveDegree_relativeDifferentials_eq_two_mul_genus_sub_two`
(`StacksFrontier/AlgebraicGeometry/Curves/DifferentialsDegreeGenus.lean`) cannot be built in this
tree: its import chain

`DifferentialsDegreeGenus → VanishingResults.DualizingSheafDegree →
GenusCurve.SmoothCurveDifferentials → GenusCurve.DualizingDegree →
InvertibleModuleEndomorphismOverField → IntegralTransformQcoh.Equivalence → … →
FunctorsModuleCategories.FinitelyPresented → RingTheory.Module.FinitePresentation.Colimit`

reaches the broken `Colimit.lean`. The proof of 0C1A only needs, from that chain,
`finrank_end_eq_one_of_isInvertible` (`InvertibleModuleEndomorphismOverField`), which
`RamanujanWeil.Arith.C7InvEnd` already vendors (`RamanujanWeil.C7.finrank_end_eq_one_of_isInvertible`,
same statement). Every other ingredient lives in modules that do not reach `Colimit.lean`
(`RiemannHurwitzGenus` is imported, as in the library, for the instance
`isInvertible_relativeDifferentials_of_isCurve` that the statement of 0C1A uses).

This file copies, with the same statements and proofs:

* from `GenusCurve.DualizingDegree`: `invertibleCurveDegree_eq_two_mul_genus_sub_two`,
  `finrank_cohomologyOverField_one_dualizingSheafOverField_of_isInvertible` (the one use of
  `finrank_end_eq_one_of_isInvertible` redirected to the C7 copy) and
  `invertibleCurveDegree_dualizingSheafOverField_of_isInvertible`;
* from `GenusCurve.SmoothCurveDifferentials`: `isInvertible_relativeDifferentials_of_isCurve` and
  `isInvertible_dualizingSheafOverField_of_isCurve`;
* from `Curves.DifferentialsDegreeGenus`:
  `invertibleCurveDegree_relativeDifferentials_eq_two_mul_genus_sub_two` (Stacks 0C1A).
-/

noncomputable section

open CategoryTheory

universe u

namespace RamanujanWeil.Arith.TAlbR4.DiffDeg

open AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

attribute [local instance high] HasDerivedCategory.standard

/-! ### From `GenusCurve.DualizingDegree` -/

/-- **An invertible module with `h⁰ = g` and `h¹ = 1` has degree `2g - 2`**, on a proper scheme of
dimension at most one over `k` with `H⁰(X, 𝒪_X) = k`. -/
theorem invertibleCurveDegree_eq_two_mul_genus_sub_two (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (h0 : Module.finrank k (cohomologyOverField k f L 0) = genus f)
    (h1 : Module.finrank k (cohomologyOverField k f L 1) = 1) :
    invertibleCurveDegree k f hdim L = 2 * (genus f : ℤ) - 2 := by
  have h := finrank_sub_finrank_eq_invertibleCurveDegree_add_genus k f hdim L
  rw [h0, h1] at h
  push_cast at h
  linarith

/-- **`dim_k H¹(X, ω_X) = 1` when `ω_X` is invertible**, on a proper scheme of dimension at most
one over `k` with `H⁰(X, 𝒪_X) = k`. -/
theorem finrank_cohomologyOverField_one_dualizingSheafOverField_of_isInvertible (k : Type u)
    [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] (hdim : topologicalKrullDim X ≤ 1)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Stacks.Duality.dualizingSheafOverField f)] :
    Module.finrank k (cohomologyOverField k f (Stacks.Duality.dualizingSheafOverField f) 1) =
      1 := by
  let := modulesLinearOverField k f
  have := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank k f
    (Stacks.Duality.dualizingSheafOverField f) 1
  have := finiteDimensional_cohomologyOverField_of_isProper k f
    (Stacks.Duality.dualizingSheafOverField f) 1
  rw [← Subspace.dual_finrank_eq, ← (Stacks.Duality.homDualizingSheafLinearEquiv f hdim
      (Stacks.Duality.dualizingSheafOverField f) (isQuasicoherent_of_isCoherent _)).finrank_eq]
  exact RamanujanWeil.C7.finrank_end_eq_one_of_isInvertible k f _

/-- **`deg(ω_X) = 2g - 2` when `ω_X` is invertible**, on a proper scheme of dimension at most one
over `k` with `H⁰(X, 𝒪_X) = k`. -/
theorem invertibleCurveDegree_dualizingSheafOverField_of_isInvertible (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] (hdim : topologicalKrullDim X ≤ 1)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Stacks.Duality.dualizingSheafOverField f)] :
    invertibleCurveDegree k f hdim (Stacks.Duality.dualizingSheafOverField f) =
      2 * (genus f : ℤ) - 2 :=
  invertibleCurveDegree_eq_two_mul_genus_sub_two k f hdim _
    (Stacks.Duality.finrank_cohomologyOverField_zero_dualizingSheafOverField f hdim)
    (finrank_cohomologyOverField_one_dualizingSheafOverField_of_isInvertible k f hdim)

/-! ### From `GenusCurve.SmoothCurveDifferentials` -/

section SmoothCurve

variable {k : Type u} [Field k] {X : Scheme.{u}} (pX : X ⟶ Spec (.of k)) [IsCurve k pX]
  [Smooth pX] [IsProper pX]

/-- `Ω_{X/k}` of a smooth curve is invertible, being finite locally free of rank one. -/
theorem isInvertible_relativeDifferentials_of_isCurve {Y : Scheme.{u}}
    (qY : Y ⟶ Spec (.of k)) [IsCurve k qY] [Smooth qY] :
    SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentials qY) := by
  have := smoothOfRelativeDimension_one_of_isCurve k qY
  have := Scheme.Hom.isFiniteLocallyFreeOfRank_one_relativeDifferentials qY
  exact Stacks.RingedSpace.isInvertible_of_isFiniteLocallyFreeOfRank_one Y.toRingedSpace _

/-- **The dualizing sheaf of a smooth proper curve is invertible**: it is isomorphic to
`Ω_{X/k}` (clause (6) of [Stacks, Tag 0BS2]), which is finite locally free of rank one. -/
theorem isInvertible_dualizingSheafOverField_of_isCurve :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Stacks.Duality.dualizingSheafOverField pX) := by
  have := smoothOfRelativeDimension_one_of_isCurve k pX
  have := isInvertible_relativeDifferentials_of_isCurve pX
  exact Stacks.SheafOfModules.isInvertible_of_iso _ _
    (Stacks.Duality.nonempty_dualizingSheafOverField_iso_relativeDifferentials pX).some.symm

end SmoothCurve

/-! ### From `Curves.DifferentialsDegreeGenus` -/

section Differentials

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsCurve k f]
  [Smooth f] [IsProper f] [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)]

/-- **Stacks Project, Tag 0C1A, second equality.** Let `X` be a smooth proper curve over a field
`k` with `H⁰(X, 𝒪_X) = k`, of genus `g`. Then `deg(Ω_{X/k}) = 2g - 2`: `Ω_{X/k} ≅ ω_X` by
Tag 0BS2 (6), and `deg(ω_X) = 2g - 2` (Tag 0C19 for the Gorenstein curve `X`). Vendored copy of
`AlgebraicGeometry.invertibleCurveDegree_relativeDifferentials_eq_two_mul_genus_sub_two`. -/
theorem invertibleCurveDegree_relativeDifferentials_eq_two_mul_genus_sub_two :
    invertibleCurveDegree k f (le_of_eq (IsCurve.topologicalKrullDim_eq_one (f := f)))
        (Scheme.Hom.relativeDifferentials f) = 2 * genus f - 2 := by
  have := smoothOfRelativeDimension_one_of_isCurve _ f
  have := isInvertible_dualizingSheafOverField_of_isCurve f
  rw [invertibleCurveDegree_eq_of_iso k f _
    (Stacks.Duality.nonempty_dualizingSheafOverField_iso_relativeDifferentials f).some.symm]
  exact invertibleCurveDegree_dualizingSheafOverField_of_isInvertible k f _

end Differentials

end RamanujanWeil.Arith.TAlbR4.DiffDeg
