import RamanujanWeil.Arith.DeuringG3Div
import RamanujanWeil.Arith.DeuringPLinkPhi

/-!
# C3 — Lang's theorem on points from the quadratic relation

If `α² − tα + q = 0` in `End(X)` and `q + 1 − t ≠ 0`, then `y ↦ α(y) − y` is onto `X(k)`
(`exists_lang`): `(α − 1)(α − (t − 1)) = −[q + 1 − t]` and `[n]` is onto.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace RamanujanWeil.Arith.Deuring.Geom

open Stacks.Groupoids

variable {k : Type u} [Field k] [IsAlgClosed k]
  {X : Over (Spec (.of k))} [GrpObj X] [IsCommMonObj X] [AlgebraicGeometry.IsAbelianVariety k X]

/-- **Lang's theorem on points.** -/
theorem exists_lang (α : X ⟶ X) [IsMonHom α] (t q : ℤ)
    (hα : endPolyEval α (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C q) = 1)
    (hn : q + 1 - t ≠ 0) (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    ∃ y : 𝟙_ (Over (Spec (.of k))) ⟶ X, (y ≫ α) * y⁻¹ = x := by
  obtain ⟨y, hy⟩ := exists_zpow_eq_point (-(q + 1 - t)) (neg_ne_zero.mpr hn) x
  rw [RamanujanWeil.Arith.Deuring.PLink.endPolyEval_quadratic_eq] at hα
  have hq : (y ≫ α ≫ α) * (y ≫ α) ^ (-t) * y ^ q = 1 := by
    have := congrArg (y ≫ ·) hα
    simp only [MonObj.comp_mul, GrpObj.comp_div, GrpObj.comp_zpow, Category.comp_id,
      MonObj.comp_one] at this
    rw [div_eq_mul_inv, ← zpow_neg] at this
    exact this
  refine ⟨(y ≫ α) * y ^ (1 - t), ?_⟩
  rw [MonObj.mul_comp, GrpObj.zpow_comp, ← hy, Category.assoc]
  generalize y ≫ α ≫ α = Z at hq ⊢
  generalize y ≫ α = Y at hq ⊢
  have hZ : Z = (Y ^ (-t) * y ^ q)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← mul_assoc]; exact hq
  subst hZ
  have e1 : Y ^ (1 - t) = Y * Y ^ (-t) := by rw [sub_eq_add_neg, zpow_add, zpow_one]
  have e2 : y ^ (1 - t) = y * y ^ (-t) := by rw [sub_eq_add_neg, zpow_add, zpow_one]
  have e3 : y ^ (-(q + 1 - t)) = (y ^ q)⁻¹ * y⁻¹ * y ^ t := by
    rw [show -(q + 1 - t) = -q + -1 + t by ring, zpow_add, zpow_add, zpow_neg, zpow_neg, zpow_one]
  have e4 : y ^ (-t) = (y ^ t)⁻¹ := zpow_neg y t
  have e5 : Y ^ (-t) = (Y ^ t)⁻¹ := zpow_neg Y t
  rw [e1, e2, e3, e4, e5]
  simp only [mul_inv, inv_inv]
  generalize Y ^ t = P
  generalize y ^ t = R
  generalize y ^ q = Q
  rw [show P * Q⁻¹ * (Y * P⁻¹) * (Y⁻¹ * (y⁻¹ * R)) =
      (P * P⁻¹) * (Y * Y⁻¹) * (Q⁻¹ * y⁻¹ * R) by ac_rfl]
  rw [mul_inv_cancel, mul_inv_cancel, one_mul, one_mul]

end RamanujanWeil.Arith.Deuring.Geom

