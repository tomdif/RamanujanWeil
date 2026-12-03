import RamanujanWeil.Arith.TDichR4_A2Serre
import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.SmoothDualizingModule

/-!
# Dichotomy leaves A1 and A2, unconditional

`TDich5.omega_trivial` and `TDichR4.chi_dual_eq_of_isInvertible_of_0FVV` took
[Stacks, Tag 0FVV (7)] (`ω_X ≅ ⋀^d Ω_{X/k}`) as a hypothesis because its source module had
no `.olean`. It is now built, so both hold outright.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.MonObj
open Stacks.Duality Stacks.Groupoids

universe u

noncomputable section

namespace RamanujanWeil.Arith.TDichR5

variable {k : Type u} [Field k]

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory in
/-- [Stacks, Tag 0FVV (7)] for an abelian surface: `ω_B ≅ ⋀² Ω_{B/k}`. -/
theorem omega_iso_wedge (B : Over (Spec (.of k))) [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety k B] (h2 : abelianVarietyDimension B = 2) :
    haveI : CompactSpace B.left := QuasiCompact.compactSpace_of_compactSpace B.hom
    haveI : QuasiSeparatedSpace B.left := quasiSeparatedSpace_of_quasiSeparated B.hom
    Nonempty (Stacks.Duality.relativeDualizingModule B.hom
        (Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs B.hom)
        (Stacks.Duality.DerivedPushforward.derivedStructureSheaf (Spec (.of k))) ≅
      Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials B.hom) ((2 : ℕ) : ℤ)) := by
  have : SmoothOfRelativeDimension 2 B.hom := (TDich5.smooth_and_exteriorPower_trivial B h2).1
  exact (Stacks.Duality.nonempty_relativeDualizingComplex_iso_and_relativeDualizingModule_iso_of_smooth
    B.hom 2).2

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory in
/-- **Leaf A1 (dichotomy), unconditional.** -/
theorem omega_trivial (B : Over (Spec (.of k))) [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety k B] (h2 : abelianVarietyDimension B = 2) :
    haveI : CompactSpace B.left := QuasiCompact.compactSpace_of_compactSpace B.hom
    haveI : QuasiSeparatedSpace B.left := quasiSeparatedSpace_of_quasiSeparated B.hom
    SmoothOfRelativeDimension 2 B.hom ∧
    Nonempty (Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials B.hom) 2 ≅
      SheafOfModules.unit B.left.ringCatSheaf) ∧
    Nonempty (Stacks.Duality.relativeDualizingModule B.hom
        (Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs B.hom)
        (Stacks.Duality.DerivedPushforward.derivedStructureSheaf (Spec (.of k))) ≅
      SheafOfModules.unit B.left.ringCatSheaf) :=
  TDich5.omega_trivial B h2 (omega_iso_wedge B h2)

/-- **Leaf A2 (dichotomy), unconditional.** `χ(M^∨) = χ(M)` for invertible `M` on an abelian
surface. -/
theorem chi_dual_eq_of_isInvertible (B : Over (Spec (.of k))) [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety k B] (h2 : abelianVarietyDimension B = 2)
    (M : B.left.Modules)
    [SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 M] :
    haveI : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
    haveI : M.IsCoherent := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible B.left M
    haveI : (Stacks.Duality.dualModule M).IsCoherent := TDichR4.isCoherent_dual M
    eulerCharacteristic k B.hom (Stacks.Duality.dualModule M) = eulerCharacteristic k B.hom M :=
  TDichR4.chi_dual_eq_of_isInvertible_of_0FVV B h2 (omega_iso_wedge B h2) M

end RamanujanWeil.Arith.TDichR5
