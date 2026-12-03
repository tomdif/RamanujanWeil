import RamanujanWeil.Arith.B6CurveCocycle
import RamanujanWeil.Arith.B6Gen
import RamanujanWeil.Arith.B6Curve
import RamanujanWeil.Arith.B6Family

/-!
# C10 — commuting theta elements give commuting factor maps

If `θ_y θ_x = θ' θ_y` in the theta group, the composite factor maps along `t_y t_x` and
`t_x t_y` agree (`curve_comm`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WeierstrassCurve WeierstrassCurve.Affine

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  Stacks.Zeta Stacks.AlgebraicGeometry.ReflexiveModules

open scoped Classical

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]
  (S : Jac.JacSite W₀)

lemma pullbackCongr_trans_app {X Y : Scheme.{u}} {f g k : X ⟶ Y} (a : f = g) (b : g = k)
    (M : Y.Modules) :
    (Scheme.Modules.pullbackCongr a).hom.app M ≫ (Scheme.Modules.pullbackCongr b).hom.app M =
      (Scheme.Modules.pullbackCongr (a.trans b)).hom.app M := by
  subst a; subst b; simp [Scheme.Modules.pullbackCongr]

set_option maxHeartbeats 800000 in
/-- **Commuting theta elements give commuting composite factor maps.** -/
theorem curve_comm (hAJ : AbelJacobiMathlib W₀ S) {N : ℕ} (hN : 2 ≤ N)
    (LD : LineWithDivisor S.J.hom (DJ W₀ S N)) (θy θx θ' : Amb (Wbar W₀))
    (hy : θy ∈ thetaGroup (Wbar W₀) (DGeom.rrSpace (Wbar W₀) N))
    (hx : θx ∈ thetaGroup (Wbar W₀) (DGeom.rrSpace (Wbar W₀) N))
    (hθ : θy * θx = θ' * θy)
    (τy τx : S.J.left ⟶ S.J.left) [IsOpenImmersion τy] [IsDominant τy] [IsOpenImmersion τx]
    [IsDominant τx] [IsOpenImmersion (τy ≫ τx)] [IsDominant (τy ≫ τx)]
    (hτy : tJ W₀ S (ajEquiv W₀ S θy.right.toAdd) = τy)
    (hτx : tJ W₀ S (ajEquiv W₀ S θx.right.toAdd) = τx)
    (hτ' : tJ W₀ S (ajEquiv W₀ S θ'.right.toAdd) = τx)
    (hcomm : τy ≫ τx = τx ≫ τy)
    (Φy : LD.L.restrict τy ⟶ LD.L) (Φx : LD.L.restrict τx ⟶ LD.L) (Φ' : LD.L.restrict τx ⟶ LD.L)
    (h₁ : stalkMapOfHom Φy (genericPoint S.J.left)
      ((genericStalkRestrictAddEquiv τy LD.L).symm (genericValue S.J.left LD.L LD.s)) =
      ΨJ W₀ S (θy.left : Kf (Wbar W₀)) • genericValue S.J.left LD.L LD.s)
    (h₂ : stalkMapOfHom Φx (genericPoint S.J.left)
      ((genericStalkRestrictAddEquiv τx LD.L).symm (genericValue S.J.left LD.L LD.s)) =
      ΨJ W₀ S (θx.left : Kf (Wbar W₀)) • genericValue S.J.left LD.L LD.s)
    (h₃ : stalkMapOfHom Φ' (genericPoint S.J.left)
      ((genericStalkRestrictAddEquiv τx LD.L).symm (genericValue S.J.left LD.L LD.s)) =
      ΨJ W₀ S (θ'.left : Kf (Wbar W₀)) • genericValue S.J.left LD.L LD.s) :
    (Scheme.Modules.pullbackComp τy τx).inv.app LD.L ≫
        (Scheme.Modules.pullback τy).map (Scheme.Modules.pullbackForm LD.L τx Φx) ≫
        Scheme.Modules.pullbackForm LD.L τy Φy =
      (Scheme.Modules.pullbackCongr hcomm).hom.app LD.L ≫
        (Scheme.Modules.pullbackComp τx τy).inv.app LD.L ≫
        (Scheme.Modules.pullback τx).map (Scheme.Modules.pullbackForm LD.L τy Φy) ≫
        Scheme.Modules.pullbackForm LD.L τx Φ' := by
  letI := AlgebraicGeometry.modulesLinear (AlgebraicClosure K) S.J
  have h3mem : θy * θx ∈ thetaGroup (Wbar W₀) (DGeom.rrSpace (Wbar W₀) N) :=
    (thetaGroup _ _).mul_mem hy hx
  have hτ3 : tJ W₀ S (ajEquiv W₀ S (θy * θx).right.toAdd) = τy ≫ τx := by
    rw [← hτy, ← hτx, tJ_add W₀ S hAJ]
    rfl
  obtain ⟨Φ3, hΦ3⟩ := exists_thetaIso_of_eq W₀ S hAJ hN h3mem LD (τy ≫ τx) hτ3
  have hone : θy * θx = (θy * θx) * SemidirectProduct.inl
      (Units.map (algebraMap (AlgebraicClosure K) (Kf (Wbar W₀))).toMonoidHom 1) := by
    simp
  have e1 := curve_pull_cocycle W₀ S hAJ LD θy θx (θy * θx) 1 hone τy τx (τy ≫ τx) hτy rfl
    Φy Φx Φ3.hom h₁ h₂ hΦ3
  have hone' : θ' * θy = (θy * θx) * SemidirectProduct.inl
      (Units.map (algebraMap (AlgebraicClosure K) (Kf (Wbar W₀))).toMonoidHom 1) := by
    rw [hθ]; simp
  have e2 := curve_pull_cocycle W₀ S hAJ LD θ' θy (θy * θx) 1 hone' τx τy (τy ≫ τx) hτ' hcomm.symm
    Φ' Φy Φ3.hom h₃ h₁ hΦ3
  rw [e1, e2, ← Category.assoc, pullbackCongr_trans_app]

section Fam

variable {ℓ : ℕ} (h : DGeomGaps W₀ S ℓ) (n : ℕ) (hAJ : AbelJacobiMathlib W₀ S) (hN : 2 ≤ ℓ ^ (n + 1))
  (LD : LineWithDivisor S.J.hom (DJ W₀ S (ℓ ^ (n + 1))))

set_option maxHeartbeats 1600000 in
/-- **`curve_comm` for two families of lifts.** -/
theorem fam_comm (σ σ' : Tor S.J (ℓ ^ (n + 1)) → (thetaFamilyOf W₀ S h).G n)
    (hσ : ∀ x, ((thetaFamilyOf W₀ S h).H n).p (σ x) = Multiplicative.ofAdd x)
    (hσ' : ∀ x, ((thetaFamilyOf W₀ S h).H n).p (σ' x) = Multiplicative.ofAdd x)
    (y x : Tor S.J (ℓ ^ (n + 1)))
    (hθ : famθ W₀ S h n σ y * famθ W₀ S h n σ x = famθ W₀ S h n σ' x * famθ W₀ S h n σ y)
    (hcomm : famτ W₀ S y ≫ famτ W₀ S x = famτ W₀ S x ≫ famτ W₀ S y) :
    (Scheme.Modules.pullbackComp (famτ W₀ S y) (famτ W₀ S x)).inv.app LD.L ≫
        (Scheme.Modules.pullback (famτ W₀ S y)).map (famψ W₀ S h n σ hσ hAJ hN LD x) ≫
        famψ W₀ S h n σ hσ hAJ hN LD y =
      (Scheme.Modules.pullbackCongr hcomm).hom.app LD.L ≫
        (Scheme.Modules.pullbackComp (famτ W₀ S x) (famτ W₀ S y)).inv.app LD.L ≫
        (Scheme.Modules.pullback (famτ W₀ S x)).map (famψ W₀ S h n σ hσ hAJ hN LD y) ≫
        famψ W₀ S h n σ' hσ' hAJ hN LD x :=
  curve_comm W₀ S hAJ hN LD _ _ _ (σ y).2 (σ x).2 hθ (famτ W₀ S y) (famτ W₀ S x)
    (fam_hτ W₀ S h n σ hσ y) (fam_hτ W₀ S h n σ hσ x) (fam_hτ W₀ S h n σ' hσ' x) hcomm _ _ _
    (famΦ_spec W₀ S h n σ hσ hAJ hN LD y) (famΦ_spec W₀ S h n σ hσ hAJ hN LD x)
    (famΦ_spec W₀ S h n σ' hσ' hAJ hN LD x)

end Fam

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

