import RamanujanWeil.Arith.C4FrobTrans
import RamanujanWeil.Arith.DeuringG7DGeomTheta

/-!
# C4 — the coefficient Frobenius preserves `L(N·O)`
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine RamanujanWeil.C4

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

universe u

variable {F : Type u} [Field F] (W : Affine F) [W.IsElliptic] [DecidableEq F]
  (e : F ≃+* F) (hW : WeierstrassCurve.map W (e : F →+* F) = W)

theorem φK_smul (a : F) (v : Kf W) : φK W e hW (a • v) = e a • φK W e hW v := by
  rw [Algebra.smul_def, map_mul, frobK_const, ← Algebra.smul_def]

theorem φK_rrGens {N : ℕ} {v : Kf W} (hv : v ∈ rrGens W N) : φK W e hW v = v := by
  rcases hv with ⟨i, -, rfl⟩ | ⟨j, -, rfl⟩
  · rw [map_pow, frobK_genX]
  · rw [map_mul, map_pow, frobK_genX, frobK_genY]

/-- **`φ(L(N·O)) ⊆ L(N·O)`.** -/
theorem φK_mem_rrSpace {N : ℕ} {v : Kf W} (hv : v ∈ rrSpace W N) :
    φK W e hW v ∈ rrSpace W N := by
  induction hv using Submodule.span_induction with
  | mem x hx => rw [φK_rrGens W e hW hx]; exact Submodule.subset_span hx
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [φK_smul]; exact Submodule.smul_mem _ _ hx

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

