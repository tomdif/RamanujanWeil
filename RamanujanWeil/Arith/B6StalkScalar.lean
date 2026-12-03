import RamanujanWeil.Arith.B6Lin
import StacksFrontier.AlgebraicGeometry.Divisors.ReflexiveEquivalence.StalkDescent

/-!
# B6 — base scalars on stalks

On stalks, the `R`-linear structure acts through the germ of the image of the scalar.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry.ReflexiveModules

universe u

namespace RamanujanWeil.B6

/-- The global function given by a base scalar. -/
noncomputable def baseGlobal (R : Type u) [CommRing R] (Z : Over (Spec (.of R))) (c : R) :
    Γ(Z.left, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ Z.hom.appTop).hom c

/-- **Base scalars on stalks.** -/
theorem stalkMapOfHom_baseSmul (R : Type u) [CommRing R] (Z : Over (Spec (.of R)))
    {M N : Z.left.Modules} (c : R) (φ : M ⟶ N) (x : Z.left) (m : M.presheaf.stalk x) :
    stalkMapOfHom (letI := AlgebraicGeometry.modulesLinear R Z; c • φ) x m =
      Z.left.presheaf.germ ⊤ x trivial (baseGlobal R Z c) • stalkMapOfHom φ x m := by
  letI := AlgebraicGeometry.modulesLinear R Z
  obtain ⟨V, hxV, s, rfl⟩ := M.presheaf.exists_germ_eq m
  have hnat {P Q : Z.left.Modules} (f : P ⟶ Q) (t : Γ(P, V)) :
      stalkMapOfHom f x (P.presheaf.germ V x hxV t) =
        Q.presheaf.germ V x hxV (Scheme.Modules.Hom.app f V t) :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV f.mapPresheaf t
  rw [hnat, hnat]
  have happ := modulesLinear_smul_val_app R Z c φ (op V) s
  refine (congrArg (N.presheaf.germ V x hxV) happ).trans ?_
  refine (PresheafOfModules.germ_smul N.val x V hxV _ _).trans ?_
  congr 1
  exact Z.left.presheaf.germ_res_apply (homOfLE le_top) x hxV (baseGlobal R Z c)

end RamanujanWeil.B6

