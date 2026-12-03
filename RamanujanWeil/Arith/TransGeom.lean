import RamanujanWeil.Arith.DeuringG7AJCore
import RamanujanWeil.Arith.DeuringG1Point
import RamanujanWeil.Arith.DeuringG6Etale

/-!
# Geometric translations on `E_W` (bridge B2, part 1)

Through the Abel–Jacobi isomorphism `aj : E_W ≅ J_W` (genus one), the translation of `J_W` by
`aj(P)` gives an automorphism `transE P` of `E_W` over `k̄`. On `k̄`-points it is Mathlib's
`Q ↦ Q + P` (`secEquiv_comp_transE`), by additivity of Abel–Jacobi on points
(`AbelJacobiMathlib`, proved through the class-group bridge).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open WeierstrassCurve WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

open Stacks.Groupoids RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin
  RamanujanWeil.Ihara Stacks.EtaleCohomology Stacks.PicardFunctor
  AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.Arith.Deuring.Geom.G6

open scoped Classical

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]
  (S : Jac.JacSite W₀)

instance isCommMonObj_J : IsCommMonObj S.J :=
  isCommMonObj_of_isProper_of_geometricallyIntegral S.J

/-- **Translation by `P` on `E_W`**, through Abel–Jacobi. -/
def transE (P : ((Wbar W₀)⁄(AlgebraicClosure K)).Point) :
    curveOver S.B S.hX S.hk S.f ⟶ curveOver S.B S.hX S.hk S.f :=
  S.aj ≫ (G6.translate (ajEquiv W₀ S P)).hom ≫ inv S.aj

/-- Abel–Jacobi on points is multiplicative. -/
theorem ajEquiv_add (hAJ : AbelJacobiMathlib W₀ S) (P Q : ((Wbar W₀)⁄(AlgebraicClosure K)).Point) :
    ajEquiv W₀ S (P + Q) = ajEquiv W₀ S P * ajEquiv W₀ S Q := by
  obtain ⟨e, he⟩ := hAJ
  have key : ∀ R, e R = Additive.ofMul (ajEquiv W₀ S R) := by
    intro R
    obtain ⟨z, rfl⟩ := (secEquiv W₀ S).surjective R
    rw [ajEquiv_secEquiv]
    exact he z
  have h := map_add e P Q
  rw [key, key, key] at h
  exact h

/-- **`transE P` adds `P` on `k̄`-points.** -/
theorem secEquiv_comp_transE (hAJ : AbelJacobiMathlib W₀ S) (z : Sec W₀ S)
    (P : ((Wbar W₀)⁄(AlgebraicClosure K)).Point) :
    secEquiv W₀ S (z ≫ transE W₀ S P) = secEquiv W₀ S z + P := by
  apply (ajEquiv W₀ S).injective
  rw [ajEquiv_secEquiv, transE]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, G6.comp_translate_hom, add_comm, ajEquiv_add W₀ S hAJ, ajEquiv_secEquiv,
    toUnit_unit, Category.id_comp]

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom
