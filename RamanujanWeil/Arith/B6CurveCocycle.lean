import RamanujanWeil.Arith.B6Pull

/-!
# B6 — the curve cocycle with its central scalar

If `θ₁ θ₂ = θ₃ · (c, 0)` in the algebraic theta group, the pullback forms of the curve theta
isomorphisms satisfy `pc⁻¹ ≫ τ₁^* ψ₂ ≫ ψ₁ = (pullbackCongr) ≫ c • ψ₃`.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  Stacks.Zeta Stacks.AlgebraicGeometry.ReflexiveModules

open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]
  (S : Jac.JacSite W₀)

set_option maxHeartbeats 800000 in
/-- **The curve cocycle with its central scalar.** -/
theorem curve_pull_cocycle (hAJ : AbelJacobiMathlib W₀ S) {N : ℕ}
    (LD : LineWithDivisor S.J.hom (DJ W₀ S N)) (θ₁ θ₂ θ₃ : Amb (Wbar W₀))
    (c : (AlgebraicClosure K)ˣ)
    (hθ : θ₁ * θ₂ = θ₃ * SemidirectProduct.inl
      (Units.map (algebraMap (AlgebraicClosure K) (Kf (Wbar W₀))).toMonoidHom c))
    (τ₁ τ₂ τ₃ : S.J.left ⟶ S.J.left) [IsOpenImmersion τ₁] [IsDominant τ₁] [IsOpenImmersion τ₂]
    [IsDominant τ₂] [IsOpenImmersion τ₃] [IsDominant τ₃]
    (hτ₁ : tJ W₀ S (ajEquiv W₀ S θ₁.right.toAdd) = τ₁) (h : τ₁ ≫ τ₂ = τ₃)
    (Φ₁ : LD.L.restrict τ₁ ⟶ LD.L) (Φ₂ : LD.L.restrict τ₂ ⟶ LD.L) (Φ₃ : LD.L.restrict τ₃ ⟶ LD.L)
    (h₁ : stalkMapOfHom Φ₁ (genericPoint S.J.left)
      ((genericStalkRestrictAddEquiv τ₁ LD.L).symm (genericValue S.J.left LD.L LD.s)) =
      ΨJ W₀ S (θ₁.left : Kf (Wbar W₀)) • genericValue S.J.left LD.L LD.s)
    (h₂ : stalkMapOfHom Φ₂ (genericPoint S.J.left)
      ((genericStalkRestrictAddEquiv τ₂ LD.L).symm (genericValue S.J.left LD.L LD.s)) =
      ΨJ W₀ S (θ₂.left : Kf (Wbar W₀)) • genericValue S.J.left LD.L LD.s)
    (h₃ : stalkMapOfHom Φ₃ (genericPoint S.J.left)
      ((genericStalkRestrictAddEquiv τ₃ LD.L).symm (genericValue S.J.left LD.L LD.s)) =
      ΨJ W₀ S (θ₃.left : Kf (Wbar W₀)) • genericValue S.J.left LD.L LD.s) :
    letI := AlgebraicGeometry.modulesLinear (AlgebraicClosure K) S.J
    (Scheme.Modules.pullbackComp τ₁ τ₂).inv.app LD.L ≫
        (Scheme.Modules.pullback τ₁).map (Scheme.Modules.pullbackForm LD.L τ₂ Φ₂) ≫
        Scheme.Modules.pullbackForm LD.L τ₁ Φ₁ =
      (Scheme.Modules.pullbackCongr h).hom.app LD.L ≫
        ((c : AlgebraicClosure K) • Scheme.Modules.pullbackForm LD.L τ₃ Φ₃) := by
  letI := AlgebraicGeometry.modulesLinear (AlgebraicClosure K) S.J
  have h₃' : stalkMapOfHom ((c : AlgebraicClosure K) • Φ₃) (genericPoint S.J.left)
      ((genericStalkRestrictAddEquiv τ₃ LD.L).symm (genericValue S.J.left LD.L LD.s)) =
      (ΨJ W₀ S (algebraMap (AlgebraicClosure K) (Kf (Wbar W₀)) c) * ΨJ W₀ S (θ₃.left : Kf (Wbar W₀))) •
        genericValue S.J.left LD.L LD.s := by
    rw [stalkMapOfHom_baseSmul (AlgebraicClosure K) S.J (c : AlgebraicClosure K) Φ₃, h₃, smul_smul,
      ΨJ_const]
  have hl := congrArg (fun g : Amb (Wbar W₀) => ((g.left : (Kf (Wbar W₀))ˣ) : Kf (Wbar W₀))) hθ
  simp only [SemidirectProduct.mul_left, Units.val_mul, unitsTrans_apply,
    SemidirectProduct.left_inl] at hl
  have hf : ΨJ W₀ S (algebraMap (AlgebraicClosure K) (Kf (Wbar W₀)) c) *
        ΨJ W₀ S (θ₃.left : Kf (Wbar W₀)) =
      Stacks.Chow.functionFieldEquiv_openImmersion τ₁ (ΨJ W₀ S (θ₂.left : Kf (Wbar W₀))) *
        ΨJ W₀ S (θ₁.left : Kf (Wbar W₀)) := by
    rw [ffe_ΨJ_of_eq W₀ S hAJ _ τ₁ hτ₁, ← map_mul, ← map_mul]
    congr 1
    rw [mul_comm (trans _ _ _), hl]
    simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe, AlgHom.commutes]
    exact mul_comm _ _
  rw [curve_pull_compose W₀ S LD τ₁ τ₂ τ₃ h Φ₁ Φ₂ ((c : AlgebraicClosure K) • Φ₃) _ _ _ h₁ h₂ h₃'
    hf]
  simp only [Scheme.Modules.pullbackForm, Linear.comp_smul]

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

