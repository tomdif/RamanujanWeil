import RamanujanWeil.Arith.B8JTheta
import RamanujanWeil.Arith.B6StalkScalar

/-!
# B6 — constants on `J`

`Ψ_J` sends a constant `c ∈ k̄` to the germ of the base scalar `c` of `J` over `Spec k̄`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

open scoped Classical

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]
  (S : Jac.JacSite W₀)

lemma ΨJ_const (c : AlgebraicClosure K) :
    ΨJ W₀ S (algebraMap (AlgebraicClosure K) (Kf (Wbar W₀)) c) =
      (S.J.left.germToFunctionField ⊤).hom (RamanujanWeil.B6.baseGlobal (AlgebraicClosure K) S.J c) := by
  rw [ΨJ_apply, Ψ_const]
  unfold cE
  rw [dffm_germ_top]
  congr 1
  unfold RamanujanWeil.B6.baseGlobal
  rw [← ιJ_comp_gw W₀ S, Scheme.Hom.comp_appTop]
  rfl

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

