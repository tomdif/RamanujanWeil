import RamanujanWeil.Arith.B6Gen

/-!
# B6 — the curve cocycle in pullback form

`pc⁻¹ ≫ τ₁^* ψ₂ ≫ ψ₁ = (pullbackCongr h) ≫ ψ₃` for the pullback forms `ψᵢ` of curve theta
isomorphisms with multipliers `f₃ = τ₁^♯ f₂ · f₁`, and the scaled version `ψ₃' = c • ψ₃`.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

lemma restrictFunctorCongr_refl_app {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (M : Y.Modules) : (restrictFunctorCongr (rfl : f = f)).hom.app M = 𝟙 _ := by
  ext U : 2
  simp
  rfl

lemma pullbackCongr_refl_app {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) :
    (pullbackCongr (rfl : f = f)).hom.app M = 𝟙 _ := rfl

lemma pullbackForm_congr {X : Scheme.{u}} (L : X.Modules) {τ τ' : X ⟶ X} [IsOpenImmersion τ]
    [IsOpenImmersion τ'] (h : τ = τ') (Φ : L.restrict τ' ⟶ L) :
    pullbackForm L τ ((restrictFunctorCongr h).hom.app L ≫ Φ) =
      (pullbackCongr h).hom.app L ≫ pullbackForm L τ' Φ := by
  subst h
  rw [restrictFunctorCongr_refl_app, pullbackCongr_refl_app, Category.id_comp, Category.id_comp]

end AlgebraicGeometry.Scheme.Modules

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  Stacks.Zeta Stacks.AlgebraicGeometry.ReflexiveModules

open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]
  (S : Jac.JacSite W₀)

set_option maxHeartbeats 400000 in
/-- **The curve cocycle in pullback form.** -/
theorem curve_pull_compose {N : ℕ} (LD : LineWithDivisor S.J.hom (DJ W₀ S N))
    (τ₁ τ₂ τ₃ : S.J.left ⟶ S.J.left) [IsOpenImmersion τ₁] [IsDominant τ₁] [IsOpenImmersion τ₂]
    [IsDominant τ₂] [IsOpenImmersion τ₃] [IsDominant τ₃] (h : τ₁ ≫ τ₂ = τ₃)
    (Φ₁ : LD.L.restrict τ₁ ⟶ LD.L) (Φ₂ : LD.L.restrict τ₂ ⟶ LD.L) (Φ₃ : LD.L.restrict τ₃ ⟶ LD.L)
    (f₁ f₂ f₃ : S.J.left.functionField)
    (h₁ : stalkMapOfHom Φ₁ (genericPoint S.J.left)
      ((genericStalkRestrictAddEquiv τ₁ LD.L).symm (genericValue S.J.left LD.L LD.s)) =
      f₁ • genericValue S.J.left LD.L LD.s)
    (h₂ : stalkMapOfHom Φ₂ (genericPoint S.J.left)
      ((genericStalkRestrictAddEquiv τ₂ LD.L).symm (genericValue S.J.left LD.L LD.s)) =
      f₂ • genericValue S.J.left LD.L LD.s)
    (h₃ : stalkMapOfHom Φ₃ (genericPoint S.J.left)
      ((genericStalkRestrictAddEquiv τ₃ LD.L).symm (genericValue S.J.left LD.L LD.s)) =
      f₃ • genericValue S.J.left LD.L LD.s)
    (hf : f₃ = Stacks.Chow.functionFieldEquiv_openImmersion τ₁ f₂ * f₁) :
    (Scheme.Modules.pullbackComp τ₁ τ₂).inv.app LD.L ≫
        (Scheme.Modules.pullback τ₁).map (Scheme.Modules.pullbackForm LD.L τ₂ Φ₂) ≫
        Scheme.Modules.pullbackForm LD.L τ₁ Φ₁ =
      (Scheme.Modules.pullbackCongr h).hom.app LD.L ≫ Scheme.Modules.pullbackForm LD.L τ₃ Φ₃ := by
  rw [Scheme.Modules.pullback_compose_eq,
    curve_compose_gen W₀ S LD τ₁ τ₂ τ₃ h Φ₁ Φ₂ Φ₃ f₁ f₂ f₃ h₁ h₂ h₃ hf,
    Scheme.Modules.pullbackForm_congr]

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

