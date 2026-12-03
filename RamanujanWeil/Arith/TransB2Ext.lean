import RamanujanWeil.Arith.TransB2

/-! # Bridge B2 on the whole function field: `τ_P^* ∘ Ψ = Ψ ∘ trans_P` for every `P ≠ 0`. -/

universe u

open AlgebraicGeometry CategoryTheory WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
open scoped Classical

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]

/-- **Bridge B2**: for `P ≠ 0`, pulling back along the geometric translation `τ_P` is the
algebraic translation `trans W P`, through `Ψ : k̄(W) ≃ k̄(E_W)`. -/
theorem pullback_transE (S : Jac.JacSite W₀) (hAJ : AbelJacobiMathlib W₀ S)
    (P : ((Wbar W₀)⁄(AlgebraicClosure K)).Point) (hP : P ≠ 0) (f : Kf (Wbar W₀)) :
    dominantFunctionFieldMap (transE W₀ S P).left (Ψ W₀ f) =
      Ψ W₀ (trans (Wbar W₀) P f) := by
  obtain ⟨x₀, y₀, h, hQ⟩ : ∃ (x₀ y₀ : AlgebraicClosure K)
      (h : ((Wbar W₀)⁄(AlgebraicClosure K)).Nonsingular x₀ y₀), -P = Point.some x₀ y₀ h := by
    cases hc : -P with
    | zero => exact absurd (neg_eq_zero.1 hc) hP
    | some x₀ y₀ h => exact ⟨x₀, y₀, h, rfl⟩
  have hPe : P = -(Point.some x₀ y₀ h) := by rw [← hQ, neg_neg]
  subst hPe
  have key : (dominantFunctionFieldMap (transE W₀ S (-(Point.some x₀ y₀ h))).left).comp
      (Ψ W₀).toRingHom =
      (Ψ W₀).toRingHom.comp (trans (Wbar W₀) (-(Point.some x₀ y₀ h))).toRingHom :=
    IsLocalization.ringHom_ext (nonZeroDivisors (Rg (Wbar W₀))) (RingHom.ext fun r =>
      pullback_transE_alg W₀ S hAJ h r)
  exact RingHom.congr_fun key f

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

#print axioms RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge.pullback_transE
