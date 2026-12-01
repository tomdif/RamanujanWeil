import RamanujanWeil.Arith.B8JTheta
import RamanujanWeil.Arith.B6Mult
import RamanujanWeil.Arith.B6Translate

/-!
# The curve cocycle on `J_W` (bridge B6, part 7)

For `θ₁, θ₂` in the algebraic theta group with translation parts `P₁, P₂, P₁ + P₂ ≠ 0`, the
theta isomorphisms on `J_W` compose to the one of `θ₁ θ₂`:
`restrictCompose Φ_{θ₁} Φ_{θ₂} = (restrictFunctorCongr) ≫ Φ_{θ₁θ₂}` (`curve_compose_J`), for any
choice of the three isomorphisms with the generic-stalk property of `exists_thetaIso_J`.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory WeierstrassCurve WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  Stacks.Zeta Stacks.AlgebraicGeometry.ReflexiveModules RamanujanWeil.Arith.Deuring.Geom.G6
open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]
  (S : Jac.JacSite W₀)

/-- Translation on `J_W` acts on `Ψ_J`-coordinates as the algebraic translation. -/
lemma tJ_ΨJ (hAJ : AbelJacobiMathlib W₀ S) {P : ((Wbar W₀)⁄(AlgebraicClosure K)).Point}
    (w : Kf (Wbar W₀)) :
    dominantFunctionFieldMap (tJ W₀ S (ajEquiv W₀ S P)) (ΨJ W₀ S w) =
      ΨJ W₀ S (trans (Wbar W₀) P w) := by
  have hB2 : dominantFunctionFieldMap (X := Jac.Ew W₀) (S := Jac.Ew W₀)
      ((transE W₀ S P).left : Jac.Ew W₀ ⟶ Jac.Ew W₀) (Ψ W₀ w) =
      Ψ W₀ (trans (Wbar W₀) P w) := pullback_transE_all W₀ S hAJ P w
  have hc : dominantFunctionFieldMap (tJ W₀ S (ajEquiv W₀ S P))
        (dominantFunctionFieldMap (ιJ W₀ S) (Ψ W₀ w)) =
      dominantFunctionFieldMap (ιJ W₀ S) (dominantFunctionFieldMap (X := Jac.Ew W₀) (S := Jac.Ew W₀)
        ((transE W₀ S P).left : Jac.Ew W₀ ⟶ Jac.Ew W₀) (Ψ W₀ w)) := by
    rw [← RingHom.comp_apply, ← Stacks.Chow.dominantFunctionFieldMap_comp, ← RingHom.comp_apply,
      ← Stacks.Chow.dominantFunctionFieldMap_comp, dffm_congr (tJ_comp_ι W₀ S P)]
  change dominantFunctionFieldMap (tJ W₀ S (ajEquiv W₀ S P))
      (dominantFunctionFieldMap (ιJ W₀ S) (Ψ W₀ w)) =
    dominantFunctionFieldMap (ιJ W₀ S) (Ψ W₀ (trans (Wbar W₀) P w))
  rw [hc, hB2]

/-- Translations by sums compose. -/
lemma tJ_add (hAJ : AbelJacobiMathlib W₀ S) (P Q : ((Wbar W₀)⁄(AlgebraicClosure K)).Point) :
    tJ W₀ S (ajEquiv W₀ S P) ≫ tJ W₀ S (ajEquiv W₀ S Q) = tJ W₀ S (ajEquiv W₀ S (P + Q)) := by
  rw [ajEquiv_add W₀ S hAJ, tJ, tJ, tJ, translate_mul_hom, Over.comp_left]

set_option maxHeartbeats 400000 in
/-- **The curve cocycle on `J_W`.** -/
theorem curve_compose_J (hAJ : AbelJacobiMathlib W₀ S) {N : ℕ}
    (LD : LineWithDivisor S.J.hom (DJ W₀ S N)) {θ₁ θ₂ : Amb (Wbar W₀)}
    (Φ₁ : LD.L.restrict (tJ W₀ S (ajEquiv W₀ S θ₁.right.toAdd)) ⟶ LD.L)
    (Φ₂ : LD.L.restrict (tJ W₀ S (ajEquiv W₀ S θ₂.right.toAdd)) ⟶ LD.L)
    (Φ₁₂ : LD.L.restrict (tJ W₀ S (ajEquiv W₀ S (θ₁.right.toAdd + θ₂.right.toAdd))) ⟶ LD.L)
    (h₁ : stalkMapOfHom Φ₁ (genericPoint S.J.left)
      ((genericStalkRestrictAddEquiv (tJ W₀ S (ajEquiv W₀ S θ₁.right.toAdd)) LD.L).symm
        (genericValue S.J.left LD.L LD.s)) =
      ΨJ W₀ S (θ₁.left : Kf (Wbar W₀)) • genericValue S.J.left LD.L LD.s)
    (h₂ : stalkMapOfHom Φ₂ (genericPoint S.J.left)
      ((genericStalkRestrictAddEquiv (tJ W₀ S (ajEquiv W₀ S θ₂.right.toAdd)) LD.L).symm
        (genericValue S.J.left LD.L LD.s)) =
      ΨJ W₀ S (θ₂.left : Kf (Wbar W₀)) • genericValue S.J.left LD.L LD.s)
    (h₁₂ : stalkMapOfHom Φ₁₂ (genericPoint S.J.left)
      ((genericStalkRestrictAddEquiv
        (tJ W₀ S (ajEquiv W₀ S (θ₁.right.toAdd + θ₂.right.toAdd))) LD.L).symm
        (genericValue S.J.left LD.L LD.s)) =
      ΨJ W₀ S ((θ₁ * θ₂).left : Kf (Wbar W₀)) • genericValue S.J.left LD.L LD.s) :
    Scheme.Modules.restrictCompose (tJ W₀ S (ajEquiv W₀ S θ₁.right.toAdd))
        (tJ W₀ S (ajEquiv W₀ S θ₂.right.toAdd)) LD.L Φ₁ Φ₂ =
      (Scheme.Modules.restrictFunctorCongr (tJ_add W₀ S hAJ _ _)).hom.app LD.L ≫ Φ₁₂ := by
  apply hom_ext_of_genericStalk S.J.left
  intro m
  obtain ⟨a, ha⟩ : ∃ a, (genericStalkRestrictAddEquiv (tJ W₀ S (ajEquiv W₀ S θ₁.right.toAdd) ≫ tJ W₀ S (ajEquiv W₀ S θ₂.right.toAdd)) LD.L) m = a • genericValue S.J.left LD.L LD.s :=
    ⟨(genericBasisEquiv S.J.left LD.L LD.s LD.hs).symm ((genericStalkRestrictAddEquiv (tJ W₀ S (ajEquiv W₀ S θ₁.right.toAdd) ≫ tJ W₀ S (ajEquiv W₀ S θ₂.right.toAdd)) LD.L) m), by
      rw [← genericBasisEquiv_apply S.J.left LD.L LD.s LD.hs, LinearEquiv.apply_symm_apply]⟩
  have hm : m = Stacks.Chow.functionFieldEquiv_openImmersion (tJ W₀ S (ajEquiv W₀ S θ₁.right.toAdd) ≫ tJ W₀ S (ajEquiv W₀ S θ₂.right.toAdd)) a • (genericStalkRestrictAddEquiv (tJ W₀ S (ajEquiv W₀ S θ₁.right.toAdd) ≫ tJ W₀ S (ajEquiv W₀ S θ₂.right.toAdd)) LD.L).symm (genericValue S.J.left LD.L LD.s) := by
    rw [← E_symm_smul, ← ha, AddEquiv.symm_apply_apply]
  have hc : stalkMapOfHom ((Scheme.Modules.restrictFunctorCongr (tJ_add W₀ S hAJ _ _)).hom.app LD.L)
      (genericPoint S.J.left) ((genericStalkRestrictAddEquiv (tJ W₀ S (ajEquiv W₀ S θ₁.right.toAdd) ≫ tJ W₀ S (ajEquiv W₀ S θ₂.right.toAdd)) LD.L).symm (genericValue S.J.left LD.L LD.s)) =
      (genericStalkRestrictAddEquiv (tJ W₀ S (ajEquiv W₀ S (θ₁.right.toAdd + θ₂.right.toAdd))) LD.L).symm (genericValue S.J.left LD.L LD.s) := by
    apply (genericStalkRestrictAddEquiv (tJ W₀ S (ajEquiv W₀ S (θ₁.right.toAdd + θ₂.right.toAdd))) LD.L).injective
    rw [E_congr, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rw [hm, Stacks.AlgebraicGeometry.ReflexiveEquivalence.stalkMapOfHom_smul,
    Stacks.AlgebraicGeometry.ReflexiveEquivalence.stalkMapOfHom_smul,
    stalk_restrictCompose (tJ W₀ S (ajEquiv W₀ S θ₁.right.toAdd)) (tJ W₀ S (ajEquiv W₀ S θ₂.right.toAdd)) LD.L Φ₁ Φ₂ (genericValue S.J.left LD.L LD.s) _ _ h₁ h₂, stalkMapOfHom_comp_apply, hc, h₁₂]
  congr 2
  rw [SemidirectProduct.mul_left, Units.val_mul, unitsTrans_apply, map_mul, ← tJ_ΨJ W₀ S hAJ,
    mul_comm]
  rfl

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

#print axioms RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge.curve_compose_J
