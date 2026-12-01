import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# C4 — points along a ring homomorphism of fields

`ptMap f : W.Point →+ (W.map f).Point`, `(x, y) ↦ (f x, f y)`, for an injective `f : F →+* L`
(Mathlib's `Point.map` needs algebra maps over the base); `castPt` along an equality of curves.
-/

open WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

namespace RamanujanWeil.C4

universe u v

variable {F : Type u} {L : Type v} [Field F] [Field L] [DecidableEq F] [DecidableEq L]
  (W : Affine F) (f : F →+* L)

/-- Points along a ring homomorphism. -/
def ptMap : W.Point →+ (W.map f).toAffine.Point where
  toFun P := match P with
    | 0 => 0
    | .some x y h => .some (f x) (f y) ((W.map_nonsingular f.injective x y).mpr h)
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
    · rw [Point.add_of_Y_eq hxy.left hxy.right,
        Point.add_of_Y_eq (congr_arg _ hxy.left) <| by rw [hxy.right, map_negY]]
    · have hxy' : ¬(f x₁ = f x₂ ∧ f y₁ = (W.map f).toAffine.negY (f x₂) (f y₂)) := fun h =>
        hxy ⟨f.injective h.1, f.injective (by rw [h.2, map_negY])⟩
      rw [Point.add_some hxy, Point.add_some hxy']
      change Point.some _ _ _ = Point.some _ _ _
      simp only [Point.some.injEq]
      rw [map_slope, map_addX, map_addY]
      exact ⟨rfl, rfl⟩

theorem ptMap_some {x y : F} (h : W.Nonsingular x y) :
    ptMap W f (.some x y h) = .some (f x) (f y) ((W.map_nonsingular f.injective x y).mpr h) :=
  rfl

/-- Transport of points along an equality of curves. -/
def castPt {D D' : Affine L} (h : D = D') : D.Point →+ D'.Point := by
  subst h; exact AddMonoidHom.id _

theorem castPt_some {D D' : Affine L} (h : D = D') {x y : L} (hn : D.Nonsingular x y) :
    castPt h (.some x y hn) = .some x y (h ▸ hn) := by
  subst h; rfl

end RamanujanWeil.C4

