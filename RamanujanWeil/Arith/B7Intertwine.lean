import RamanujanWeil.Arith.B7Coords

/-!
# B7 — the curve factor maps are the theta representation in coordinates

`coordRR (T_x t) = thetaRep (σ x) (coordRR t)`.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 Stacks.Zeta
  RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.LevelDescent

open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]
  (S : Jac.JacSite W₀) {ℓ : ℕ} (h : DGeomGaps W₀ S ℓ) (n : ℕ)
  (σ : Tor S.J (ℓ ^ (n + 1)) → (thetaFamilyOf W₀ S h).G n)
  (hσ : ∀ x, ((thetaFamilyOf W₀ S h).H n).p (σ x) = Multiplicative.ofAdd x)
  (hAJ : AbelJacobiMathlib W₀ S) (hN : 2 ≤ ℓ ^ (n + 1))
  (LD : LineWithDivisor S.J.hom (DJ W₀ S (ℓ ^ (n + 1))))

/-- **Intertwining**: in coordinates, `T_x` is `thetaRep (σ x)`. -/
theorem coordRR_famT (x : Tor S.J (ℓ ^ (n + 1))) (t : SecJ W₀ S LD) :
    coordRR W₀ S (by omega) LD (famT W₀ S h n σ hσ hAJ hN LD x t) =
      thetaRep (Wbar W₀) (DGeom.rrSpace (Wbar W₀) (ℓ ^ (n + 1))) (σ x)
        (coordRR W₀ S (by omega) LD t) := by
  apply Subtype.ext
  apply (ΨJ W₀ S).injective
  refine (ΨJ_coordRR W₀ S _ LD _).trans ?_
  refine (famT_coord W₀ S h n σ hσ hAJ hN LD x t).trans ?_
  have e1 := ffe_ΨJ_of_eq W₀ S hAJ _ (famτ W₀ S x) (fam_hτ W₀ S h n σ hσ x)
    ((coordRR W₀ S (by omega) LD t : DGeom.rrSpace (Wbar W₀) (ℓ ^ (n + 1))) : Kf (Wbar W₀))
  have e2 := ΨJ_coordRR W₀ S (by omega) LD t
  refine Eq.trans ?_ (congrArg (ΨJ W₀ S) (thetaRep_apply _ _ _ _)).symm
  refine Eq.trans ?_ (congrArg (ΨJ W₀ S) (thetaAct_apply _ _ _)).symm
  refine Eq.trans ?_ (map_mul (ΨJ W₀ S) _ _).symm
  refine congrArg₂ (· * ·) rfl ?_
  exact (congrArg _ e2.symm).trans e1

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

