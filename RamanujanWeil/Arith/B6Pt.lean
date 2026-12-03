import RamanujanWeil.Arith.TransGeom

/-!
# B6 — the translation point of a theta-group element

For the constructed theta family on `J_W`, the class `p g ∈ J[ℓⁿ⁺¹]` of `g = (f, P)` is the
Abel–Jacobi image `aj P`, so the twist by `p g` is the translation `t_{aj P}` of the curve
theta isomorphisms.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open WeierstrassCurve WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

open Stacks.Groupoids RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

open scoped Classical

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]
  (S : Jac.JacSite W₀)

lemma aj_choose_apply (hAJ : AbelJacobiMathlib W₀ S) (R : ((Wbar W₀)⁄(AlgebraicClosure K)).Point) :
    hAJ.choose R = Additive.ofMul (ajEquiv W₀ S R) := by
  obtain ⟨z, rfl⟩ := (secEquiv W₀ S).surjective R
  rw [ajEquiv_secEquiv]
  exact hAJ.choose_spec z

/-- **The class of a theta-group element is the Abel–Jacobi image of its translation.** -/
lemma pt_thetaFamily_p {ℓ : ℕ} (h : DGeomGaps W₀ S ℓ) (n : ℕ) (g : (thetaFamilyOf W₀ S h).G n) :
    pt (Multiplicative.toAdd (((thetaFamilyOf W₀ S h).H n).p g)) =
      ajEquiv W₀ S (((show thetaGroup (Wbar W₀) (rrSpace (Wbar W₀) (ℓ ^ (n + 1))) from g) :
        Amb (Wbar W₀)).right.toAdd) :=
  congrArg Additive.toMul (aj_choose_apply W₀ S h.aj _)

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

