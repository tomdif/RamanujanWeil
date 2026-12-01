import RamanujanWeil.Arith.DeuringG7ThetaJTwist
import RamanujanWeil.Arith.B6Translate

/-!
# C3 — a twisted Frobenius conjugates translations

For a twist `ψ` of `π_X` (`ψ ≫ π = F_X`, `π ≫ ψ = F_X`) with `π` epi,
`t_{c π} ≫ ψ = ψ ≫ t_c` (`translate_comp_twist`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

open RamanujanWeil.Arith.Deuring.Geom RamanujanWeil.Arith.Deuring.Geom.Jac
  RamanujanWeil.Arith.Deuring.Geom.G6 RamanujanWeil.Arith.Deuring.Descent

variable {K : Type u} [Field K] [Fintype K]

/-- `t_c ≫ π = π ≫ t_{c π}` for a homomorphism `π`. -/
theorem translate_comp_monHom {X : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj X]
    [IsCommMonObj X] (πX : X ⟶ X) [IsMonHom πX] (c : 𝟙_ _ ⟶ X) :
    (translate c).hom ≫ πX = πX ≫ (translate (c ≫ πX)).hom := by
  rw [comp_translate_hom]
  change ((toUnit X ≫ c) * 𝟙 X) ≫ πX = _
  rw [MonObj.mul_comp, Category.id_comp, Category.assoc]

/-- **A twisted Frobenius conjugates translations**: `t_{c π} ≫ ψ = ψ ≫ t_c`. -/
theorem translate_comp_twist {X : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj X]
    [IsCommMonObj X] (πX : X ⟶ X) [IsMonHom πX] [Epi πX.left] (ψ : X.left ≅ X.left)
    (hψ : IsTwist πX ψ) (c : 𝟙_ _ ⟶ X) :
    (translate (c ≫ πX)).hom.left ≫ ψ.hom = ψ.hom ≫ (translate c).hom.left := by
  rw [← cancel_epi πX.left]
  have h1 := congrArg CommaMorphism.left (translate_comp_monHom πX c)
  simp only [Over.comp_left] at h1
  rw [← Category.assoc, ← h1, Category.assoc, hψ.π_ψ, ← Category.assoc, hψ.π_ψ]
  exact (FX_nat (K := K) (X := X) (Y := X) _).symm

end RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

