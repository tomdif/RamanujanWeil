import RamanujanWeil.Arith.B7CurveCoord

/-!
# B7 — pulled-back global sections and the curve factor maps

`pullTop τ L t` is the pullback of a global section along `τ` (the unit of the pullback–pushforward
adjunction at `⊤`). The left-adjoint comparison `restrictFunctorIsoPullback` carries the restricted
section to it, so the pullback-form factor maps act in coordinates as in `famΦ_coord`.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WeierstrassCurve WeierstrassCurve.Affine
  Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

/-- The pullback of a global section along `f`. -/
abbrev pullTop {Y Z : Scheme.{u}} (f : Y ⟶ Z) (M : Z.Modules) (t : Γ(M, ⊤)) :
    Γ((pullback f).obj M, f ⁻¹ᵁ ⊤) :=
  Hom.app ((pullbackPushforwardAdjunction f).unit.app M) ⊤ t

theorem restrictFunctorIsoPullback_hom_restrictUnit {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    [IsOpenImmersion f] (M : Z.Modules) (t : Γ(M, ⊤)) :
    Hom.app ((restrictFunctorIsoPullback f).app M).hom (f ⁻¹ᵁ ⊤)
        (Hom.app ((restrictAdjunction f).unit.app M) ⊤ t) = pullTop f M t := by
  have hu := ConcreteCategory.congr_hom (congrArg (fun φ => Hom.app φ ⊤)
    (Adjunction.unit_leftAdjointUniq_hom_app (restrictAdjunction f)
      (pullbackPushforwardAdjunction f) M)) t
  exact hu

theorem restrictFunctorIsoPullback_inv_pullTop {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    [IsOpenImmersion f] (M : Z.Modules) (t : Γ(M, ⊤)) :
    Hom.app ((restrictFunctorIsoPullback f).inv.app M) (f ⁻¹ᵁ ⊤) (pullTop f M t) =
      Hom.app ((restrictAdjunction f).unit.app M) ⊤ t := by
  rw [← restrictFunctorIsoPullback_hom_restrictUnit]
  change Hom.app (((restrictFunctorIsoPullback f).app M).hom ≫
      ((restrictFunctorIsoPullback f).app M).inv) (f ⁻¹ᵁ ⊤) _ = _
  rw [Iso.hom_inv_id]
  rfl

end AlgebraicGeometry.Scheme.Modules

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  Stacks.Zeta Stacks.AlgebraicGeometry.ReflexiveModules RamanujanWeil.Arith.Deuring.Geom.G7

open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]
  (S : Jac.JacSite W₀) {ℓ : ℕ} (h : DGeomGaps W₀ S ℓ) (n : ℕ)
  (σ : Tor S.J (ℓ ^ (n + 1)) → (thetaFamilyOf W₀ S h).G n)
  (hσ : ∀ x, ((thetaFamilyOf W₀ S h).H n).p (σ x) = Multiplicative.ofAdd x)
  (hAJ : AbelJacobiMathlib W₀ S) (hN : 2 ≤ ℓ ^ (n + 1))
  (LD : LineWithDivisor S.J.hom (DJ W₀ S (ℓ ^ (n + 1))))

/-- The action `T_x t := ψ_x (τ_x^* t)` of the factor map on global sections. -/
abbrev famT (x : Tor S.J (ℓ ^ (n + 1))) (t : Γ(LD.L, ⊤)) : Γ(LD.L, ⊤) :=
  Scheme.Modules.Hom.app (famψ W₀ S h n σ hσ hAJ hN LD x) (famτ W₀ S x ⁻¹ᵁ ⊤)
    (Scheme.Modules.pullTop (famτ W₀ S x) LD.L t)

/-- **The factor maps in coordinates**: `coord (T_x t) = Ψ_J(θ_x) · τ_x^♯ (coord t)`. -/
theorem famT_coord (x : Tor S.J (ℓ ^ (n + 1))) (t : Γ(LD.L, ⊤)) :
    genericCoord S.J.left LD.L LD.s LD.hs (famT W₀ S h n σ hσ hAJ hN LD x t) =
      ΨJ W₀ S ((famθ W₀ S h n σ x).left : Kf (Wbar W₀)) *
        Stacks.Chow.functionFieldEquiv_openImmersion (famτ W₀ S x)
          (genericCoord S.J.left LD.L LD.s LD.hs t) := by
  have e := Scheme.Modules.restrictFunctorIsoPullback_inv_pullTop (famτ W₀ S x) LD.L t
  have hc := famΦ_coord W₀ S h n σ hσ hAJ hN LD x t
  refine Eq.trans ?_ hc
  congr 1
  change Scheme.Modules.Hom.app (famΦ W₀ S h n σ hσ hAJ hN LD x).hom _
      (Scheme.Modules.Hom.app ((Scheme.Modules.restrictFunctorIsoPullback (famτ W₀ S x)).inv.app
        LD.L) _ (Scheme.Modules.pullTop (famτ W₀ S x) LD.L t)) = _
  rw [e]
  rfl

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

