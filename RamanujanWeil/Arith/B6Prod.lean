import RamanujanWeil.Arith.DeuringG6Etale

/-!
# Translations on a product of group objects (bridge B6, part 1)

For commutative group objects `A, A'` over `Spec k`, translation by `(x, x')` on `A ⊗ A'` is the
product of the translations (`translate_lift_hom`).
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G6

variable {k : Type u} [Field k] {A A' : Over (Spec (.of k))} [GrpObj A] [IsCommMonObj A]
  [GrpObj A'] [IsCommMonObj A']

/-- **Translation on a product is the product of translations.** -/
theorem translate_lift_hom (x : 𝟙_ (Over (Spec (.of k))) ⟶ A) (x' : 𝟙_ (Over (Spec (.of k))) ⟶ A') :
    (translate (lift x x')).hom = (translate x).hom ⊗ₘ (translate x').hom := by
  have h1 := comp_translate_hom (lift x x') (𝟙 (A ⊗ A'))
  rw [Category.id_comp] at h1
  apply CartesianMonoidalCategory.hom_ext
  · have h2 := comp_translate_hom x (fst A A')
    rw [tensorHom_fst, h1, MonObj.mul_comp, Category.assoc, lift_fst, Category.id_comp, h2]
  · have h2 := comp_translate_hom x' (snd A A')
    rw [tensorHom_snd, h1, MonObj.mul_comp, Category.assoc, lift_snd, Category.id_comp, h2]

end RamanujanWeil.Arith.Deuring.Geom.G6
