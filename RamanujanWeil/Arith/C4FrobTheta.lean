import RamanujanWeil.Arith.C4FrobAmb

/-!
# C4 — Frobenius as an endomorphism of the theta group `𝒢(L(N·O))`

`frobTheta` restricts `frobAmb`; on the projection it is `σ` on points (`frobTheta_right`), on
scalars it is `σ` on `F^×` (`frobTheta_scalar`).
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine RamanujanWeil.C4

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

universe u

variable {F : Type u} [Field F] (W : Affine F) [W.IsElliptic] [DecidableEq F]
  (e : F ≃+* F) (hW : WeierstrassCurve.map W (e : F →+* F) = W) (N : ℕ)

/-- **Frobenius on the theta group.** -/
def frobTheta : thetaGroup W (rrSpace W N) →* thetaGroup W (rrSpace W N) :=
  ((frobAmb W e hW).comp (thetaGroup W (rrSpace W N)).subtype).codRestrict _
    fun g => frobAmb_mem_thetaGroup W e hW N g.2

theorem frobTheta_val (g : thetaGroup W (rrSpace W N)) :
    (frobTheta W e hW N g : Amb W) = frobAmb W e hW g := rfl

theorem frobTheta_right (g : thetaGroup W (rrSpace W N)) :
    (frobTheta W e hW N g : Amb W).right.toAdd = σPt W e hW (g : Amb W).right.toAdd := rfl

theorem frobTheta_scalar (c : Fˣ) :
    frobTheta W e hW N (thetaScalar W (rrSpace W N) c) =
      thetaScalar W (rrSpace W N) (Units.map (e : F →+* F).toMonoidHom c) := by
  apply Subtype.ext
  rw [frobTheta_val]
  change SemidirectProduct.map _ _ _ _ = _
  ext
  · change φK W e hW (algebraMap F (Kf W) c) = algebraMap F (Kf W) (e c)
    exact frobK_const W e _ c
  · change (σPt W e hW 0) = 0
    exact map_zero _

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

