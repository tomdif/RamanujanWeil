import RamanujanWeil.Arith.C7InvEnd
import RamanujanWeil.Arith.C7H0
import RamanujanWeil.Arith.B7Descend
import RamanujanWeil.Arith.B7K4b

/-!
# C7 — endomorphisms of `L ⊠ L'` on `J × J'` are scalars
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  RamanujanWeil.Arith.Deuring.Geom.G7

variable {K : Type u} [Field K] [Fintype K] {W₀ W₁ : WeierstrassCurve K} [W₀.IsElliptic]
  [W₁.IsElliptic] {S : Jac.JacSite W₀} {S₁ : Jac.JacSite W₁}

/-- The structure map of `J × J'`. -/
abbrev prodStr (S : Jac.JacSite W₀) (S₁ : Jac.JacSite W₁) :
    pullback S.J.hom S₁.J.hom ⟶ Spec (.of (AlgebraicClosure K)) :=
  pullback.fst S.J.hom S₁.J.hom ≫ S.J.hom

instance isIso_Γ_prod : IsIso ((Scheme.ΓSpecIso (.of (AlgebraicClosure K))).inv ≫
    (prodStr S S₁).appTop) := by
  have := isAbelianVariety_tensor S.J S₁.J
  have : AlgebraicGeometry.IsIntegral (S.J ⊗ S₁.J).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (S.J ⊗ S₁.J).hom
  have : UniversallyClosed (S.J ⊗ S₁.J).hom := inferInstance
  exact RamanujanWeil.C7.isIso_ΓSpecIso_inv_appTop (AlgebraicClosure K) (S.J ⊗ S₁.J).hom

/-- **`End(L ⊠ L') = K̄`.** -/
theorem endP_scalar {N N' : ℕ} (LD : LineWithDivisor S.J.hom (DJ W₀ S N))
    (LD₁ : LineWithDivisor S₁.J.hom (DJ W₁ S₁ N'))
    (φ : externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L ⟶
      externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) :
    letI := modulesLinearOverField (AlgebraicClosure K) (prodStr S S₁)
    ∃ c : AlgebraicClosure K, φ = c • 𝟙 _ := by
  haveI : SheafOfModules.IsInvertible (pullback S.J.hom S₁.J.hom).presheaf
      (pullback S.J.hom S₁.J.hom).ringCatSheaf.2
      (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) :=
    isInvertible_externalTensorProduct _ _ _ _
      (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ LD.inv)
      (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ LD₁.inv)
  exact RamanujanWeil.C7.exists_eq_smul_id_of_isInvertible (AlgebraicClosure K) (prodStr S S₁) _ φ

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

