import RamanujanWeil.Arith.DeuringG6Etale

/-!
# Translations compose (bridge B6, part 6)

On a commutative group object, `translate (x * y) = translate x ≫ translate y`.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G6

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A] [IsCommMonObj A]

/-- **Translations compose.** -/
theorem translate_mul_hom (x y : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    (translate (x * y)).hom = (translate x).hom ≫ (translate y).hom := by
  have h1 := comp_translate_hom (x * y) (𝟙 A)
  have h2 := comp_translate_hom x (𝟙 A)
  have h3 := comp_translate_hom y (translate x).hom
  rw [Category.id_comp] at h1 h2
  rw [h1, h3, h2, MonObj.comp_mul, mul_comm (toUnit A ≫ x), ← mul_assoc]

end RamanujanWeil.Arith.Deuring.Geom.G6
