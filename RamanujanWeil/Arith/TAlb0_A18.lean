import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Leaf A18: the inverse of a monoid-hom isomorphism is a monoid hom

If `e : M ≅ N` is an isomorphism between monoid objects of a monoidal category whose forward
map is a monoid morphism, then so is `e.inv`. (Proof: invert the unit and multiplication
squares using `e.hom ≫ e.inv = 𝟙`.) This is already a (nameless) instance in Mathlib
(`Mathlib/CategoryTheory/Monoidal/Mon.lean`); here we expose it under stable names, for an
arbitrary monoidal category and for `Over S` with its pullback cartesian monoidal structure,
together with the group-object form used for Jacobian/abelian-variety isomorphisms.
-/

open CategoryTheory MonoidalCategory MonObj

namespace RamanujanWeil.Arith.TAlb0

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A18.** The inverse of a monoid-hom isomorphism of monoid objects is a monoid hom. -/
theorem isMonHom_inv {M N : C} [MonObj M] [MonObj N] (e : M ≅ N) [IsMonHom e.hom] :
    IsMonHom e.inv where
  one_hom := by
    rw [Iso.comp_inv_eq, IsMonHom.one_hom]
  mul_hom := by
    rw [Iso.comp_inv_eq, Category.assoc, IsMonHom.mul_hom, ← Category.assoc,
      tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom_id,
      Category.id_comp]

/-- Group-object form: for group objects (in a cartesian monoidal category), the inverse of
an isomorphism whose forward map is a monoid hom is again a monoid hom. -/
theorem isMonHom_inv_grp {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    {G H : C} [GrpObj G] [GrpObj H] (e : G ≅ H) [IsMonHom e.hom] : IsMonHom e.inv :=
  isMonHom_inv e

end General

section OverS

variable {C : Type u} [Category.{v} C] [Limits.HasPullbacks C]

attribute [local instance] Over.cartesianMonoidalCategory

/-- **A18 over `S`.** In `Over S` (cartesian monoidal structure via pullbacks), the inverse of
an isomorphism of monoid objects whose forward map is a monoid hom is a monoid hom. -/
theorem isMonHom_inv_over {S : C} {M N : Over S} [MonObj M] [MonObj N] (e : M ≅ N)
    [IsMonHom e.hom] : IsMonHom e.inv :=
  isMonHom_inv e

end OverS

end RamanujanWeil.Arith.TAlb0

