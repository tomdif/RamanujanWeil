import RamanujanWeil.Arith.B6Prod

/-! # B6 — translations on a product, on underlying schemes -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G6

variable {k : Type u} [Field k] {A A' : Over (Spec (.of k))} [GrpObj A] [IsCommMonObj A]
  [GrpObj A'] [IsCommMonObj A']

theorem translate_lift_fst (x : 𝟙_ (Over (Spec (.of k))) ⟶ A) (x' : 𝟙_ (Over (Spec (.of k))) ⟶ A') :
    (translate (lift x x')).hom.left ≫ pullback.fst A.hom A'.hom =
      pullback.fst A.hom A'.hom ≫ (translate x).hom.left := by
  rw [← Over.fst_left, ← Over.comp_left, translate_lift_hom, tensorHom_fst, Over.comp_left]

theorem translate_lift_snd (x : 𝟙_ (Over (Spec (.of k))) ⟶ A) (x' : 𝟙_ (Over (Spec (.of k))) ⟶ A') :
    (translate (lift x x')).hom.left ≫ pullback.snd A.hom A'.hom =
      pullback.snd A.hom A'.hom ≫ (translate x').hom.left := by
  rw [← Over.snd_left, ← Over.comp_left, translate_lift_hom, tensorHom_snd, Over.comp_left]

end RamanujanWeil.Arith.Deuring.Geom.G6

