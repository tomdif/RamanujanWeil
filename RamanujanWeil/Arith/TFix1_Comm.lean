import RamanujanWeil.Arith.TAlbR2_A2
import RamanujanWeil.Arith.TAlbR2_A4
import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.PolarizationSeesaw

/-!
# Fixes for round-2 leaves A2 and A4

* `exists_zeroScheme_psi_pullback_iso'`: A2 without the `IsCommMonObj B` hypothesis (an abelian
  variety is commutative, `isCommMonObj_of_isProper_of_geometricallyIntegral`).
* `basePoint_eq_curvePowerZeroBasePoint`: A4's base point is the library's
  `curvePowerZeroBasePoint`, and `u(σ) = 1` in that spelling.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

open RamanujanWeil.Arith.Deuring.Geom Stacks.Groupoids

variable {K : Type u} [Field K] [Fintype K]

/-- **A2 without commutativity**: an abelian variety is a commutative group object. -/
theorem ThetaCurveGeom.exists_zeroScheme_psi_pullback_iso'
    {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) B] (T : ThetaCurveGeom B)
    (ψ : B.left ≅ B.left) {Ψ : T.X ⟶ T.X} [IsIso Ψ] (h : Ψ ≫ T.incl = T.incl ≫ ψ.hom) :
    letI : B.left.Over (Spec (.of (AlgebraicClosure K))) := ⟨B.hom⟩
    ∃ (L₀ : B.left.Modules) (_ : Stacks.Ample.IsInvertibleModule B.left L₀) (s₀ : Γ(L₀, ⊤))
      (_ : s₀ ≠ 0) (j : T.X ≅ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subscheme),
      T.incl = j.hom ≫ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subschemeι ∧
      Nonempty ((Scheme.Modules.pullback ψ.hom).obj L₀ ≅ L₀) := by
  haveI : IsCommMonObj B := isCommMonObj_of_isProper_of_geometricallyIntegral B
  exact T.exists_zeroScheme_psi_pullback_iso ψ h

end RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

namespace RamanujanWeil.Arith.TAlbR2

open RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ Stacks.PicardFunctor

variable {K : Type u} [Field K] [Fintype K]
  {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B] (T : ThetaCurveGeom B)
  (S : BigFppfSite.{u}) (hX : S.Contains T.X)
  (hk : S.Contains (Spec (.of (AlgebraicClosure K)))) (f : S.obj hX ⟶ S.obj hk)
  (hf : S.inclusion.map f = T.incl ≫ B.hom)
  [IsCurve (AlgebraicClosure K) (S.inclusion.map f)] [GeometricallyIrreducible (S.inclusion.map f)]
  [Smooth (S.inclusion.map f)] [IsProper (S.inclusion.map f)]
  [IsProjectiveVariety (AlgebraicClosure K) (S.inclusion.map f)]
  [(picardFunctor S hX hk f).IsRepresentable]

/-- A4's base point is the library's `curvePowerZeroBasePoint`. -/
theorem basePoint_eq_curvePowerZeroBasePoint :
    (basePoint T S hX hk f hf : Stacks.CurvePower.power (curveOver S hX hk f) 0 ⟶ _) =
      curvePowerZeroBasePoint S hX hk f T.σ (hσf T S hX hk f hf) := rfl

/-- `u(σ) = 1`, with the library's base point. -/
theorem curvePowerZeroBasePoint_comp_curveToB :
    curvePowerZeroBasePoint S hX hk f T.σ (hσf T S hX hk f hf) ≫ curveToB T S hX hk f hf = 1 :=
  basePoint_comp_curveToB T S hX hk f hf

end RamanujanWeil.Arith.TAlbR2
#print axioms RamanujanWeil.Arith.TAlbR2.curvePowerZeroBasePoint_comp_curveToB
