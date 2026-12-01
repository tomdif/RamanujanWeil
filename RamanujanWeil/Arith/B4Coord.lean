import StacksFrontier.AlgebraicGeometry.Curves.ZetaFunction.GlobalSectionsGenericStalk
import StacksFrontier.AlgebraicGeometry.Divisors.ReflexiveEquivalence.StalkDescent
import StacksFrontier.AlgebraicGeometry.Reflexive.ExtensionChain.StalkCriterion

/-!
# Coordinates of global sections under module maps (bridge B4, part 1)

For invertible modules `G, F` on an integral scheme with regular meromorphic sections `s_G, s_F`
(generic values `v_G, v_F`), a morphism `φ : G ⟶ F` whose generic stalk map sends `v_G` to
`c • v_F` multiplies coordinates by `c`: `ρ_F(φ t) = c · ρ_G(t)` (`genericCoord_hom`).
-/

universe u

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

namespace RamanujanWeil.B4

open Stacks.Zeta Stacks.AlgebraicGeometry.ReflexiveModules

variable (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] (F G : X.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property F]
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property G]
  (sF : MeromorphicSection X.sheaf F) (hsF : IsRegularMeromorphicSection X.sheaf F sF)
  (sG : MeromorphicSection X.sheaf G) (hsG : IsRegularMeromorphicSection X.sheaf G sG)

/-- **Coordinates under a module map.** -/
theorem genericCoord_hom (φ : G ⟶ F) (c : X.functionField)
    (hc : stalkMapOfHom φ (genericPoint X) (genericValue X G sG) = c • genericValue X F sF)
    (t : Γ(G, ⊤)) :
    genericCoord X F sF hsF (Scheme.Modules.Hom.app φ ⊤ t) = c * genericCoord X G sG hsG t := by
  apply (genericBasisEquiv X F sF hsF).injective
  rw [genericBasisEquiv_apply, genericBasisEquiv_apply, ← genericCoord_spec]
  have h1 := stalkMapOfHom_germ φ (genericPoint X) ⊤ trivial t
  have h2 := genericCoord_spec X G sG hsG t
  change stalkMapOfHom φ (genericPoint X) (G.presheaf.germ ⊤ (genericPoint X) trivial t) = _ at h1
  rw [h2, Stacks.AlgebraicGeometry.ReflexiveEquivalence.stalkMapOfHom_smul, hc, smul_smul, mul_comm] at h1
  exact h1.symm

end RamanujanWeil.B4
