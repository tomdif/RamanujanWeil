import RamanujanWeil.Arith.TDichR5_A3
import RamanujanWeil.Arith.TDichR5_A1full

/-!
# Dichotomy leaf A3, unconditional

`TDichR5.even_selfIntersection` took `ω_B ≅ 𝒪_B` as a hypothesis; it is now supplied by
`TDichR5.omega_trivial` (leaf A1, via Stacks 0FVV).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.Groupoids

universe u

noncomputable section

namespace RamanujanWeil.Arith.TDichR5

variable {k : Type u} [Field k]

/-- **Leaf A3 (dichotomy), unconditional.** `2(χ(M) − χ(𝒪_B)) = M·M` on an abelian surface. -/
theorem two_mul_chi_sub' (B : Over (Spec (.of k))) [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety k B] (h2 : abelianVarietyDimension B = 2)
    (hdim : topologicalKrullDim B.left ≤ (2 : ℕ))
    (M : B.left.Modules) [SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 M] :
    2 * (@eulerCharacteristic k _ B.left B.hom _ M
          (SheafOfModules.isCoherent_of_isInvertible k B.hom _) -
        @eulerCharacteristic k _ B.left B.hom _ (SheafOfModules.unit B.left.ringCatSheaf)
          (Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k B.hom)) =
      intersectionNumber k B.hom (𝟙 _) 2 hdim ![M, M] :=
  two_mul_chi_sub B h2 (omega_trivial B h2).2.2 hdim M

/-- **Leaf A3 (dichotomy), unconditional.** Self-intersections on an abelian surface are even. -/
theorem even_selfIntersection' (B : Over (Spec (.of k))) [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety k B] (h2 : abelianVarietyDimension B = 2)
    (hdim : topologicalKrullDim B.left ≤ (2 : ℕ))
    (M : B.left.Modules) [SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 M] :
    Even (intersectionNumber k B.hom (𝟙 _) 2 hdim ![M, M]) :=
  even_selfIntersection B h2 (omega_trivial B h2).2.2 hdim M

end RamanujanWeil.Arith.TDichR5
