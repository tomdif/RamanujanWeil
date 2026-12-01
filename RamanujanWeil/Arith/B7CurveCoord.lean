import RamanujanWeil.Arith.B6Family

/-!
# B7 — the curve factor maps in coordinates

The chosen theta isomorphism of `σ x` acts on global sections, in the coordinates
`genericCoord`, as multiplication by `Ψ_J (σ x).left` after the translation `τ_x^♯`.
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
  (S : Jac.JacSite W₀) {ℓ : ℕ} (h : DGeomGaps W₀ S ℓ) (n : ℕ)
  (σ : Tor S.J (ℓ ^ (n + 1)) → (thetaFamilyOf W₀ S h).G n)
  (hσ : ∀ x, ((thetaFamilyOf W₀ S h).H n).p (σ x) = Multiplicative.ofAdd x)
  (hAJ : AbelJacobiMathlib W₀ S) (hN : 2 ≤ ℓ ^ (n + 1))
  (LD : LineWithDivisor S.J.hom (DJ W₀ S (ℓ ^ (n + 1))))

/-- **The coordinate formula for the curve factor maps.** -/
theorem famΦ_coord (x : Tor S.J (ℓ ^ (n + 1))) (t : Γ(LD.L, ⊤)) :
    genericCoord S.J.left LD.L LD.s LD.hs
        (Scheme.Modules.Hom.app (famΦ W₀ S h n σ hσ hAJ hN LD x).hom ⊤
          (show Γ(LD.L.restrict (famτ W₀ S x), ⊤) from
            LD.L.presheaf.map (homOfLE (le_top : (famτ W₀ S x) ''ᵁ (⊤ : S.J.left.Opens) ≤ ⊤)).op t)) =
      ΨJ W₀ S ((famθ W₀ S h n σ x).left : Kf (Wbar W₀)) *
        Stacks.Chow.functionFieldEquiv_openImmersion (famτ W₀ S x)
          (genericCoord S.J.left LD.L LD.s LD.hs t) := by
  have hs := famΦ_spec W₀ S h n σ hσ hAJ hN LD x
  rw [← meromorphicGenericValue_restrictMeromorphicSection] at hs
  rw [genericCoord_hom S.J.left LD.L (LD.L.restrict (famτ W₀ S x)) LD.s LD.hs
      (restrictMeromorphicSection (famτ W₀ S x) LD.L LD.s)
      (isRegularMeromorphicSection_restrictMeromorphicSection (famτ W₀ S x) LD.L LD.s LD.hs)
      (famΦ W₀ S h n σ hσ hAJ hN LD x).hom _ hs,
    genericCoord_restrict (famτ W₀ S x) LD.L LD.s LD.hs t]

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

