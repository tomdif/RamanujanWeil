import RamanujanWeil.Arith.B6CurveCocycle
import RamanujanWeil.Arith.B6Pt

/-!
# B6 — the family of factor maps on one curve

For a lift `σ : J[N] → 𝒢_n` of the theta extension with defect `c` (one half of a
`GraphLevel`), the factor maps `ψ_x : t_x^* L ⟶ L` (pullback forms of the curve theta
isomorphisms of `σ x` along the translation `t_x` by `x`) satisfy
`pc⁻¹ ≫ t_x^* ψ_y ≫ ψ_x = (pullbackCongr) ≫ c(x, y) • ψ_{x+y}` (`fam_cocycle`).
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  Stacks.Zeta Stacks.AlgebraicGeometry.ReflexiveModules RamanujanWeil.Arith.Deuring.Geom.G7

open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]
  (S : Jac.JacSite W₀)

/-- Translation by a torsion point, on the underlying scheme. -/
abbrev famτ {N : ℕ} (x : Tor S.J N) : S.J.left ⟶ S.J.left := (G6.translate (pt x)).hom.left

instance {N : ℕ} (x : Tor S.J N) : IsIso (famτ W₀ S x) :=
  (inferInstance : IsIso ((Over.forget _).map (G6.translate (pt x)).hom))

lemma famτ_add {N : ℕ} (x y : Tor S.J N) : famτ W₀ S x ≫ famτ W₀ S y = famτ W₀ S (x + y) := by
  rw [← Over.comp_left, ← G6.translate_mul_hom]
  rfl

variable {ℓ : ℕ} (h : DGeomGaps W₀ S ℓ) (n : ℕ)
  (σ : Tor S.J (ℓ ^ (n + 1)) → (thetaFamilyOf W₀ S h).G n)
  (hσ : ∀ x, ((thetaFamilyOf W₀ S h).H n).p (σ x) = Multiplicative.ofAdd x)

/-- The theta-group element lifting `x`. -/
abbrev famθ (x : Tor S.J (ℓ ^ (n + 1))) : Amb (Wbar W₀) :=
  ((show thetaGroup (Wbar W₀) (rrSpace (Wbar W₀) (ℓ ^ (n + 1))) from σ x) : Amb (Wbar W₀))

include hσ in
lemma fam_hτ (x : Tor S.J (ℓ ^ (n + 1))) :
    tJ W₀ S (ajEquiv W₀ S (famθ W₀ S h n σ x).right.toAdd) = famτ W₀ S x := by
  have e := pt_thetaFamily_p W₀ S h n (σ x)
  rw [hσ, toAdd_ofAdd] at e
  rw [← e]

variable (hAJ : AbelJacobiMathlib W₀ S) (hN : 2 ≤ ℓ ^ (n + 1))
  (LD : LineWithDivisor S.J.hom (DJ W₀ S (ℓ ^ (n + 1))))

/-- The chosen curve theta isomorphism of `σ x` along `t_x`. -/
def famΦ (x : Tor S.J (ℓ ^ (n + 1))) : LD.L.restrict (famτ W₀ S x) ≅ LD.L :=
  (exists_thetaIso_of_eq W₀ S hAJ hN (σ x).2 LD (famτ W₀ S x) (fam_hτ W₀ S h n σ hσ x)).choose

lemma famΦ_spec (x : Tor S.J (ℓ ^ (n + 1))) :
    stalkMapOfHom (famΦ W₀ S h n σ hσ hAJ hN LD x).hom (genericPoint S.J.left)
        ((genericStalkRestrictAddEquiv (famτ W₀ S x) LD.L).symm
          (genericValue S.J.left LD.L LD.s)) =
      ΨJ W₀ S ((famθ W₀ S h n σ x).left : Kf (Wbar W₀)) • genericValue S.J.left LD.L LD.s :=
  (exists_thetaIso_of_eq W₀ S hAJ hN (σ x).2 LD (famτ W₀ S x) (fam_hτ W₀ S h n σ hσ x)).choose_spec

/-- The factor map `ψ_x : t_x^* L ⟶ L`. -/
abbrev famψ (x : Tor S.J (ℓ ^ (n + 1))) : (Scheme.Modules.pullback (famτ W₀ S x)).obj LD.L ⟶ LD.L :=
  Scheme.Modules.pullbackForm LD.L (famτ W₀ S x) (famΦ W₀ S h n σ hσ hAJ hN LD x).hom

/-- **The family cocycle on one curve.** -/
theorem fam_cocycle (cf : Tor S.J (ℓ ^ (n + 1)) → Tor S.J (ℓ ^ (n + 1)) → Additive (AlgebraicClosure K)ˣ)
    (hc : ∀ x y, σ x * σ y = σ (x + y) * ((thetaFamilyOf W₀ S h).H n).ι (Multiplicative.ofAdd (cf x y)))
    (x y z : Tor S.J (ℓ ^ (n + 1))) (hz : x + y = z)
    (hxy : famτ W₀ S x ≫ famτ W₀ S y = famτ W₀ S z) :
    letI := AlgebraicGeometry.modulesLinear (AlgebraicClosure K) S.J
    (Scheme.Modules.pullbackComp (famτ W₀ S x) (famτ W₀ S y)).inv.app LD.L ≫
        (Scheme.Modules.pullback (famτ W₀ S x)).map (famψ W₀ S h n σ hσ hAJ hN LD y) ≫
        famψ W₀ S h n σ hσ hAJ hN LD x =
      (Scheme.Modules.pullbackCongr hxy).hom.app LD.L ≫
        ((((Additive.toMul (cf x y)) : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) •
          famψ W₀ S h n σ hσ hAJ hN LD z) := by
  subst hz
  have hθ : famθ W₀ S h n σ x * famθ W₀ S h n σ y = famθ W₀ S h n σ (x + y) *
      SemidirectProduct.inl (Units.map (algebraMap (AlgebraicClosure K) (Kf (Wbar W₀))).toMonoidHom
        (Additive.toMul (cf x y))) :=
    congrArg Subtype.val (hc x y)
  exact curve_pull_cocycle W₀ S hAJ LD _ _ _ _ hθ (famτ W₀ S x) (famτ W₀ S y) (famτ W₀ S (x + y))
    (fam_hτ W₀ S h n σ hσ x) hxy _ _ _ (famΦ_spec W₀ S h n σ hσ hAJ hN LD x)
    (famΦ_spec W₀ S h n σ hσ hAJ hN LD y) (famΦ_spec W₀ S h n σ hσ hAJ hN LD (x + y))

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

