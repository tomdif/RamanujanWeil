import RamanujanWeil.Arith.TAlb2_A3
import RamanujanWeil.Arith.DeuringG7ThetaJ
import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.AbelJacobi

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

universe u

noncomputable section

/-!
# Leaf A4 (ThetaAlbanese): the pointed curve map `u = incl · (incl σ)⁻¹`

`curveToB : curveOver S hX hk f ⟶ B` and `basePoint_comp_curveToB : u(σ) = 1`.
`basePoint` is definitionally `Stacks.PicardFunctor.curvePowerZeroBasePoint S hX hk f T.σ _`
(`Over.homMk σ hσ` on `power _ 0 = 𝟙_`); that module is not built, so it is restated here.
-/

namespace RamanujanWeil.Arith.TAlbR2

section Generic

variable {S₀ : Scheme.{u}} {C P B : Over S₀} [GrpObj B]

/-- `u = i · (const x)⁻¹`. -/
def pointedMap (i : C ⟶ B) (x : 𝟙_ (Over S₀) ⟶ B) : C ⟶ B := i * (toUnit C ≫ x)⁻¹

theorem comp_pointedMap (i : C ⟶ B) (x : 𝟙_ (Over S₀) ⟶ B) (c : P ⟶ C)
    (h : c ≫ i = toUnit P ≫ x) : c ≫ pointedMap i x = 1 := by
  rw [pointedMap, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc,
    toUnit_unique (c ≫ toUnit C) (toUnit P), ← h, mul_inv_cancel]

end Generic

open RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ Stacks.PicardFunctor

variable {K : Type u} [Field K] [Fintype K]
  {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B] (T : ThetaCurveGeom B)
  (S : BigFppfSite.{u}) (hX : S.Contains T.X)
  (hk : S.Contains (Spec (.of (AlgebraicClosure K)))) (f : S.obj hX ⟶ S.obj hk)
  (hf : S.inclusion.map f = T.incl ≫ B.hom)

omit [Fintype K] in
include hf in
theorem hσf : T.σ ≫ S.inclusion.map f = 𝟙 _ := by rw [hf]; exact T.hσ

/-- The embedding `X ↪ B` as a morphism over `K̄` from the curve of the site. -/
def inclOver : curveOver S hX hk f ⟶ B := Over.homMk T.incl hf.symm

/-- The point `incl σ` of `B`. -/
def basePt : 𝟙_ (Over (Spec (.of (AlgebraicClosure K)))) ⟶ B :=
  Over.homMk (T.σ ≫ T.incl) (by simpa [Category.assoc] using T.hσ)

/-- **Leaf A4: the pointed curve map `u = incl · (incl σ)⁻¹ : X ⟶ B`.** -/
abbrev curveToB : curveOver S hX hk f ⟶ B :=
  pointedMap (inclOver T S hX hk f hf) (basePt T)

/-- The base point `C^0 = 𝟙_ ⟶ X` (this is `curvePowerZeroBasePoint S hX hk f T.σ _`, which is
`Over.homMk σ hσ` on `power _ 0 = 𝟙_`). -/
def basePoint : 𝟙_ (Over (Spec (.of (AlgebraicClosure K)))) ⟶ curveOver S hX hk f :=
  Over.homMk T.σ (hσf T S hX hk f hf)

/-- **Leaf A4: `u(σ) = 1`.** -/
theorem basePoint_comp_curveToB :
    basePoint T S hX hk f hf ≫ curveToB T S hX hk f hf = 1 := by
  apply comp_pointedMap
  rw [toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  ext
  rfl

end RamanujanWeil.Arith.TAlbR2
