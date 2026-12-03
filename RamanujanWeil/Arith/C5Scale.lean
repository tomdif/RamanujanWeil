import RamanujanWeil.Arith.B6ProdFamily
import RamanujanWeil.Arith.B6Gen
import RamanujanWeil.Arith.B6Lin
import RamanujanWeil.Arith.C6TensorLin
import RamanujanWeil.Arith.C1LevelMap

/-!
# C5 — scaling the lifts scales the factor maps

If `σ₂ x = σ₁ x · ι(b x)` then `ψ^{σ₂}_x = b(x) · ψ^{σ₁}_x` (`famψ_scale`), and two level
structures differing by an antidiagonal shift `(ι b, ι(−b))` have the same product descent maps
(`prodG_antidiag`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WeierstrassCurve WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6

open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]
  (S : Jac.JacSite W₀) {ℓ : ℕ} (h : DGeomGaps W₀ S ℓ) (n : ℕ)

/-- The underlying ambient element. -/
abbrev amb (g : (thetaFamilyOf W₀ S h).G n) : Amb (Wbar W₀) :=
  ((show thetaGroup (Wbar W₀) (rrSpace (Wbar W₀) (ℓ ^ (n + 1))) from g) : Amb (Wbar W₀))

/-- The scalar part of `g · ι(b)`. -/
theorem famθ_left_mul_ι (g : (thetaFamilyOf W₀ S h).G n) (b : Additive (AlgebraicClosure K)ˣ) :
    ((amb W₀ S h n (g * ((thetaFamilyOf W₀ S h).H n).ι (Multiplicative.ofAdd b))).left :
        Kf (Wbar W₀)) =
      ((amb W₀ S h n g).left : Kf (Wbar W₀)) *
        algebraMap (AlgebraicClosure K) (Kf (Wbar W₀)) (Additive.toMul b : (AlgebraicClosure K)ˣ) := by
  change ((amb W₀ S h n g).left : Kf (Wbar W₀)) *
    trans (Wbar W₀) (amb W₀ S h n g).right.toAdd
      (algebraMap (AlgebraicClosure K) (Kf (Wbar W₀)) (Additive.toMul b : (AlgebraicClosure K)ˣ)) = _
  rw [AlgHom.commutes]

variable (hAJ : AbelJacobiMathlib W₀ S) (hN : 2 ≤ ℓ ^ (n + 1))
  (LD : LineWithDivisor S.J.hom (DJ W₀ S (ℓ ^ (n + 1))))

/-- **Scaling the lifts scales the factor maps.** -/
theorem famψ_scale (σ₁ σ₂ : Tor S.J (ℓ ^ (n + 1)) → (thetaFamilyOf W₀ S h).G n)
    (hσ₁ : ∀ x, ((thetaFamilyOf W₀ S h).H n).p (σ₁ x) = Multiplicative.ofAdd x)
    (hσ₂ : ∀ x, ((thetaFamilyOf W₀ S h).H n).p (σ₂ x) = Multiplicative.ofAdd x)
    (b : Tor S.J (ℓ ^ (n + 1)) → Additive (AlgebraicClosure K)ˣ)
    (hb : ∀ x, σ₂ x = σ₁ x * ((thetaFamilyOf W₀ S h).H n).ι (Multiplicative.ofAdd (b x)))
    (x : Tor S.J (ℓ ^ (n + 1))) :
    letI := AlgebraicGeometry.modulesLinear (AlgebraicClosure K) S.J
    famψ W₀ S h n σ₂ hσ₂ hAJ hN LD x =
      ((Additive.toMul (b x) : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) •
        famψ W₀ S h n σ₁ hσ₁ hAJ hN LD x := by
  letI := AlgebraicGeometry.modulesLinear (AlgebraicClosure K) S.J
  have hΦ := curve_scale_gen W₀ S LD (famτ W₀ S x)
    ((famθ W₀ S h n σ₁ x).left : Kf (Wbar W₀))
    ((Additive.toMul (b x) : (AlgebraicClosure K)ˣ) : AlgebraicClosure K)
    (famΦ W₀ S h n σ₁ hσ₁ hAJ hN LD x).hom (famΦ W₀ S h n σ₂ hσ₂ hAJ hN LD x).hom
    (famΦ_spec W₀ S h n σ₁ hσ₁ hAJ hN LD x)
    (by
      rw [famΦ_spec W₀ S h n σ₂ hσ₂ hAJ hN LD x]
      congr 2
      change ((amb W₀ S h n (σ₂ x)).left : Kf (Wbar W₀)) = _
      rw [hb x, famθ_left_mul_ι])
  unfold famψ Scheme.Modules.pullbackForm
  rw [hΦ, Linear.comp_smul]

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil

open scoped Classical

variable {K : Type u} [Field K] [Fintype K] {W₀ W₁ : WeierstrassCurve K} [W₀.IsElliptic]
  [W₁.IsElliptic] {S : Jac.JacSite W₀} {S₁ : Jac.JacSite W₁} {ℓ : ℕ}
  (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S₁.J (ℓ ^ (n + 1))) (n : ℕ)
  (h : DGeomGaps W₀ S ℓ) (h₁ : DGeomGaps W₁ S₁ ℓ)
  (hN : 2 ≤ ℓ ^ (n + 1)) (LD : LineWithDivisor S.J.hom (DJ W₀ S (ℓ ^ (n + 1))))
  (LD₁ : LineWithDivisor S₁.J.hom (DJ W₁ S₁ (ℓ ^ (n + 1))))

/-- **An antidiagonal shift does not change the product descent maps.** -/
theorem prodG_antidiag
    (L₁ L₂ : CentralExt.GraphLevel ((thetaFamilyOf W₀ S h).H n) ((thetaFamilyOf W₁ S₁ h₁).H n)
      (v n))
    (b : Tor S.J (ℓ ^ (n + 1)) → Additive (AlgebraicClosure K)ˣ)
    (hb : ∀ x, L₂.σ x = L₁.σ x * ((thetaFamilyOf W₀ S h).H n).ι (Multiplicative.ofAdd (b x)))
    (hb' : ∀ x, L₂.σ' x =
      L₁.σ' x * ((thetaFamilyOf W₁ S₁ h₁).H n).ι (Multiplicative.ofAdd (-b x)))
    [Finite (Γ ℓ v n)] (g : Γ ℓ v n) :
    prodG v n h h₁ L₂ hN LD LD₁ g = prodG v n h h₁ L₁ hN LD LD₁ g := by
  letI := AlgebraicGeometry.modulesLinear (AlgebraicClosure K) S.J
  letI := AlgebraicGeometry.modulesLinear (AlgebraicClosure K) S₁.J
  set x := xOf S S₁ v n g
  have e1 := famψ_scale W₀ S h n h.aj hN LD L₁.σ L₂.σ L₁.hσ L₂.hσ b hb x
  have e2 := famψ_scale W₁ S₁ h₁ n h₁.aj hN LD₁ (σ₁ v n h h₁ L₁) (σ₁ v n h h₁ L₂)
    (hσ₁ v n h h₁ L₁) (hσ₁ v n h h₁ L₂) (fun y => -b ((v n).symm y)) (fun y => hb' _) (v n x)
  unfold prodG
  rw [e1, e2, AddEquiv.symm_apply_apply]
  have hinv : ((Additive.toMul (-b x) : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) =
      (((Additive.toMul (b x))⁻¹ : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) := rfl
  rw [hinv]
  exact prodHom_smul_inv (p := S.J.hom) (q := S₁.J.hom) (AlgebraicClosure K) LD.L LD₁.L
    S.J.hom S₁.J.hom (pullback.fst S.J.hom S₁.J.hom ≫ S.J.hom) rfl pullback.condition.symm
    _ _ _ _ _ _ _ _

/-- **A character twist scales the product descent maps by the character.** -/
theorem prodG_twistChar
    (L : CentralExt.GraphLevel ((thetaFamilyOf W₀ S h).H n) ((thetaFamilyOf W₁ S₁ h₁).H n)
      (v n))
    (χ : Tor S.J (ℓ ^ (n + 1)) →+ Additive (AlgebraicClosure K)ˣ)
    [Finite (Γ ℓ v n)] (g : Γ ℓ v n) :
    letI : Linear (AlgebraicClosure K) (pullback S.J.hom S₁.J.hom).Modules :=
      AlgebraicGeometry.modulesLinear (AlgebraicClosure K)
        (Over.mk (pullback.fst S.J.hom S₁.J.hom ≫ S.J.hom))
    prodG v n h h₁ (L.twistChar χ) hN LD LD₁ g =
      ((Additive.toMul (χ (xOf S S₁ v n g)) : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) •
        prodG v n h h₁ L hN LD LD₁ g := by
  letI := AlgebraicGeometry.modulesLinear (AlgebraicClosure K) S.J
  letI : Linear (AlgebraicClosure K) (pullback S.J.hom S₁.J.hom).Modules :=
    AlgebraicGeometry.modulesLinear (AlgebraicClosure K)
      (Over.mk (pullback.fst S.J.hom S₁.J.hom ≫ S.J.hom))
  have e1 := famψ_scale W₀ S h n h.aj hN LD L.σ (L.twistChar χ).σ L.hσ (L.twistChar χ).hσ
    (fun x => χ x) (fun x => rfl) (xOf S S₁ v n g)
  unfold prodG
  rw [e1]
  exact prodHom_smul_left (p := S.J.hom) (q := S₁.J.hom) (AlgebraicClosure K) LD.L LD₁.L
    S.J.hom (pullback.fst S.J.hom S₁.J.hom ≫ S.J.hom) rfl _ _ _ _ _ _ _ _

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

