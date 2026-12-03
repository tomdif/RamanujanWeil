import RamanujanWeil.Arith.C4Frob
import RamanujanWeil.Arith.C4Pt

/-!
# C4 — the coefficient Frobenius commutes with translations

`frobK ∘ τ_P = τ_{σP} ∘ frobK` (`frobK_trans`).
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine RamanujanWeil.C4

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

universe u

variable {F : Type u} [Field F] (W : Affine F) [W.IsElliptic] [DecidableEq F]
  (e : F ≃+* F) (hW : WeierstrassCurve.map W (e : F →+* F) = W)

theorem baseChange_self_eq : W⁄F = W := by
  change WeierstrassCurve.map W (algebraMap F F) = W
  rw [Algebra.algebraMap_self]
  exact WeierstrassCurve.map_id W

include hW in
theorem bc_map_e : (W⁄F).map (e : F →+* F) = W⁄F := by
  rw [baseChange_self_eq]; exact hW

include hW in
theorem wpoly_map_e : (wpoly W).map (mapRingHom (e : F →+* F)) = wpoly W := by
  rw [wpoly, ← map_polynomial]
  exact congrArg (fun C : WeierstrassCurve F => C.toAffine.polynomial) (bc_map_e W e hW)

/-- The Frobenius of `F(E)`. -/
abbrev φK : Kf W →+* Kf W := frobK W e (wpoly_map_e W e hW)

theorem φK_comp_algebraMap :
    (φK W e hW).comp (algebraMap F (Kf W)) = (algebraMap F (Kf W)).comp (e : F →+* F) := by
  ext a
  exact frobK_const W e _ a

include hW in
theorem kf_map_φK : (W⁄(Kf W)).map (φK W e hW) = W⁄(Kf W) := by
  change WeierstrassCurve.map (WeierstrassCurve.map W (algebraMap F (Kf W))) (φK W e hW) =
    WeierstrassCurve.map W (algebraMap F (Kf W))
  refine (WeierstrassCurve.map_map W _ _).trans ?_
  rw [φK_comp_algebraMap]
  refine (WeierstrassCurve.map_map W (e : F →+* F) _).symm.trans ?_
  rw [hW]

/-- `σ` on `E(F)`. -/
def σPt : (W⁄F).Point →+ (W⁄F).Point :=
  (castPt (bc_map_e W e hW)).comp (ptMap (W⁄F) (e : F →+* F))

/-- `σ` on `E(F(E))`. -/
def σKPt : (W⁄(Kf W)).Point →+ (W⁄(Kf W)).Point :=
  (castPt (kf_map_φK W e hW)).comp (ptMap (W⁄(Kf W)) (φK W e hW))

theorem σKPt_genPt : σKPt W e hW (genPt W) = genPt W := by
  unfold σKPt genPt
  rw [AddMonoidHom.comp_apply, ptMap_some, castPt_some]
  congr 1
  · exact frobK_genX W e _
  · exact frobK_genY W e _

theorem σKPt_bc (P : (W⁄F).Point) : σKPt W e hW (bc W P) = bc W (σPt W e hW P) := by
  rcases P with _ | ⟨x, y, h⟩
  · have h0 : (Point.zero : (W⁄F).Point) = 0 := rfl
    have hb : bc W (0 : (W⁄F).Point) = 0 := map_zero (Point.baseChange (W' := W) F (Kf W))
    rw [h0, map_zero, hb]
    exact map_zero _
  · unfold σKPt σPt
    simp only [AddMonoidHom.comp_apply, ptMap_some, castPt_some, bc, Point.baseChange,
      Point.map_some]
    congr 1
    · exact frobK_const W e _ x
    · exact frobK_const W e _ y

theorem σKPt_transPt (P : (W⁄F).Point) :
    σKPt W e hW (transPt W P) = transPt W (σPt W e hW P) := by
  rw [transPt, map_add, σKPt_genPt, σKPt_bc, transPt]

theorem φK_ptX (Q : (W⁄(Kf W)).Point) : φK W e hW (ptX W Q) = ptX W (σKPt W e hW Q) := by
  rcases Q with _ | ⟨x, y, h⟩
  · change φK W e hW 0 = ptX W (σKPt W e hW 0)
    rw [map_zero, map_zero]; rfl
  · unfold σKPt
    rw [AddMonoidHom.comp_apply, ptMap_some, castPt_some]
    rfl

theorem φK_ptY (Q : (W⁄(Kf W)).Point) : φK W e hW (ptY W Q) = ptY W (σKPt W e hW Q) := by
  rcases Q with _ | ⟨x, y, h⟩
  · change φK W e hW 0 = ptY W (σKPt W e hW 0)
    rw [map_zero, map_zero]; rfl
  · unfold σKPt
    rw [AddMonoidHom.comp_apply, ptMap_some, castPt_some]
    rfl

/-- **`φ ∘ τ_P = τ_{σP} ∘ φ`** on `F(E)`. -/
theorem frobK_trans (P : (W⁄F).Point) :
    (φK W e hW).comp (trans W P).toRingHom = (trans W (σPt W e hW P)).toRingHom.comp (φK W e hW) := by
  apply IsFractionRing.ringHom_ext (A := Rg W)
  suffices h : ((φK W e hW).comp (trans W P).toRingHom).comp (algebraMap (Rg W) (Kf W)) =
      ((trans W (σPt W e hW P)).toRingHom.comp (φK W e hW)).comp (algebraMap (Rg W) (Kf W)) from
    fun x => RingHom.congr_fun h x
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change φK W e hW (trans W P (algebraMap F (Kf W) a)) =
        trans W (σPt W e hW P) (φK W e hW (algebraMap F (Kf W) a))
      rw [AlgHom.commutes, frobK_const, AlgHom.commutes]
    · change φK W e hW (trans W P (genX W)) = trans W (σPt W e hW P) (φK W e hW (genX W))
      rw [trans_genX, frobK_genX, trans_genX, transX, φK_ptX, σKPt_transPt]
  · change φK W e hW (trans W P (genY W)) = trans W (σPt W e hW P) (φK W e hW (genY W))
    rw [trans_genY, frobK_genY, trans_genY, transY, φK_ptY, σKPt_transPt]

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

