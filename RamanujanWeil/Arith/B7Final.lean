import RamanujanWeil.Arith.B7Range
import RamanujanWeil.Arith.B7AmpleQ
import RamanujanWeil.Arith.B7Transport
import RamanujanWeil.Arith.LevelGlue
import RamanujanWeil.Arith.DeuringG7LevelSect

/-!
# B7 — `LevelSectionDescent` proved

The level quotient `Q.B` is principally polarized by the descent `N` of `L ⊠ L'`: invertible
(fpqc), ample (0DNK + 0B5V), and `h⁰ = 1` (`finrank_descended`). Every `Glue` is isomorphic to
`Q.B`, so `GlueLevelPolarized` holds, which is `LevelSectionDescent`.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory WeierstrassCurve WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  Stacks.Zeta RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil
  Stacks.Tag01VSPullbackTensor RamanujanWeil.Arith.Deuring.Geom.G6
  RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois Stacks.Descent
  RamanujanWeil.Arith.Deuring.Geom.G7.LevelDescent RamanujanWeil.Arith.Deuring.Geom.G7.LevelSect

open scoped Classical

attribute [local instance] constModObj

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K]

/-- **The level quotient is principally polarized.** -/
theorem principallyPolarized_Q {W₀ W₁ : WeierstrassCurve K} [W₀.IsElliptic] [W₁.IsElliptic]
    {S : Jac.JacSite W₀} {S₁ : Jac.JacSite W₁} {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hk : IsUnit (ℓ : AlgebraicClosure K))
    (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S₁.J (ℓ ^ (n + 1))) (n : ℕ)
    (h : DGeomGaps W₀ S ℓ) (h₁ : DGeomGaps W₁ S₁ ℓ)
    (L : CentralExt.GraphLevel ((thetaFamilyOf W₀ S h).H n) ((thetaFamilyOf W₁ S₁ h₁).H n) (v n))
    [Finite (Γ ℓ v n)] (Q : TranslationQuotient (constJ (Γ ℓ v n))) :
    PrincipallyPolarized (AlgebraicClosure K) Q.B := by
  have hN : 2 ≤ ℓ ^ (n + 1) :=
    hℓ.two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero n) ℓ)
  obtain ⟨LD⟩ := nonempty_lineWithDivisor S.J.hom (DJ W₀ S (ℓ ^ (n + 1)))
  obtain ⟨LD₁⟩ := nonempty_lineWithDivisor S₁.J.hom (DJ W₁ S₁ (ℓ ^ (n + 1)))
  haveI : IsFinite Q.q.left :=
    ((Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
      Q.q.left).mp Q.finiteLocallyFree).1
  haveI : Etale Q.q.left := etale_q Q
  haveI : Surjective Q.q.left := Q.surjective
  obtain ⟨N, ⟨ε⟩⟩ := exists_descent Q.q.left (action Q) (descDatum v n h h₁ L hN LD LD₁ Q)
  have e : (Scheme.Modules.pullback Q.q.left).obj N.obj ≅
      externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L :=
    galoisModuleIso Q.q.left (action Q) ε
  have hinv : Stacks.SheafOfModules.IsInvertible Q.B.left.presheaf Q.B.left.ringCatSheaf.2 N.obj :=
    Stacks.Picard.isInvertible_of_pullback_fpqcCover N.obj N.property (galoisFpqcCover Q.q.left)
      fun _ => Stacks.Picard.isInvertible_of_iso e.symm
        (isInvertible_externalTensorProduct _ _ _ _ LD.inv LD₁.inv)
  letI := overInst Q.B
  exact ⟨N.obj, hinv, isAmple_descended (by omega) LD LD₁ (Γ ℓ v n) Q N.obj hinv e,
    finrank_descended v n h h₁ L hN LD LD₁ Q hℓ hk N ε⟩

variable (K) in
/-- **`GlueLevelPolarized`, proved.** -/
theorem glueLevelPolarized : GlueLevelPolarized K := by
  intro W W' _ _ S S' ℓ hℓ _ hk h h' v n L G
  haveI := isAbelianVariety_tensor S.J S'.J
  haveI := finite_Γ (E := S.J) (E' := S'.J) ℓ v hℓ hk n
  have : Stacks.Morphisms.IsFiniteLocallyFree
      (constantGroupSchemeObj (Γ ℓ v n) (Spec (.of (AlgebraicClosure K)))).hom :=
    isFiniteLocallyFree_constantGroupScheme (Γ ℓ v n) (Spec (.of (AlgebraicClosure K)))
  obtain ⟨Q⟩ := nonempty_translationQuotient (constJ (Γ ℓ v n)) (isTranslation_constJ _)
    (hasAffineFinitePointsInFibres_of_isProjective (S.J ⊗ S'.J).hom
      (isProjective_of_isAbelianVariety (AlgebraicClosure K) (S.J ⊗ S'.J)))
  obtain ⟨e, -⟩ := exists_iso_glue G Q
  exact principallyPolarized_of_iso e (principallyPolarized_Q hℓ hk v n h h' L Q)

variable (K) in
/-- **`LevelSectionDescent`, proved.** -/
theorem levelSectionDescent_proved : LevelSectionDescent K :=
  levelSectionDescent_of_glueLevelPolarized (glueLevelPolarized K)

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

