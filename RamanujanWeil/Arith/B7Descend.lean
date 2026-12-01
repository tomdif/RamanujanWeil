import RamanujanWeil.Arith.B6Obj
import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.InvertibleDescent
import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic
import StacksFrontier.Topology.Sheaves.Cohomology.Torsors.PicardGroupAndFirstCohomology

/-!
# B7 — descending `L ⊠ L'` to the level quotient

The descent datum `descDatum` has an invertible underlying module, so it descends to an
invertible quasi-coherent module `N` on `B = A/Γ_n` with `q^* N ≅ L ⊠ L'`
(`exists_descend_level`, Stacks 0D1V + fpqc descent of invertibility).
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

open scoped Classical

attribute [local instance] constModObj

set_option linter.unusedSectionVars false

/-- The external tensor product of invertible modules is invertible. -/
theorem isInvertible_externalTensorProduct {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (F : X.Modules) (G : Y.Modules)
    (hF : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 F)
    (hG : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 G) :
    Stacks.SheafOfModules.IsInvertible (pullback f g).presheaf (pullback f g).ringCatSheaf.2
      (externalTensorProduct f g F G) := by
  have h1 := @Stacks.InvertiblePullback.isInvertible_pullback_ringCatSheaf _ _ (pullback.fst f g) F hF
  have h2 := @Stacks.InvertiblePullback.isInvertible_pullback_ringCatSheaf _ _ (pullback.snd f g) G hG
  exact Stacks.Cohomology.Generators.isInvertible_tensorSheaf_of_isInvertible
    (pullback f g).toRingedSpace _ _ h1 h2

variable {K : Type u} [Field K] [Fintype K] {W₀ W₁ : WeierstrassCurve K} [W₀.IsElliptic]
  [W₁.IsElliptic] {S : Jac.JacSite W₀} {S₁ : Jac.JacSite W₁} {ℓ : ℕ}
  (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S₁.J (ℓ ^ (n + 1))) (n : ℕ)
  (h : DGeomGaps W₀ S ℓ) (h₁ : DGeomGaps W₁ S₁ ℓ)
  (L : CentralExt.GraphLevel ((thetaFamilyOf W₀ S h).H n) ((thetaFamilyOf W₁ S₁ h₁).H n) (v n))
  (hN : 2 ≤ ℓ ^ (n + 1)) (LD : LineWithDivisor S.J.hom (DJ W₀ S (ℓ ^ (n + 1))))
  (LD₁ : LineWithDivisor S₁.J.hom (DJ W₁ S₁ (ℓ ^ (n + 1))))
  [Finite (Γ ℓ v n)] (Q : TranslationQuotient (constJ (Γ ℓ v n)))

include h h₁ L hN in
/-- **`L ⊠ L'` descends to an invertible module on the level quotient.** -/
theorem exists_descend_level :
    ∃ N : Q.B.left.Modules, N.IsQuasicoherent ∧
      Stacks.SheafOfModules.IsInvertible Q.B.left.presheaf Q.B.left.ringCatSheaf.2 N ∧
      Nonempty ((Scheme.Modules.pullback Q.q.left).obj N ≅
        externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) := by
  haveI : IsFinite Q.q.left :=
    ((Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
      Q.q.left).mp Q.finiteLocallyFree).1
  haveI : Etale Q.q.left := etale_q Q
  haveI : Surjective Q.q.left := Q.surjective
  exact exists_isInvertible_pullback_iso_of_galoisDescentData Q.q.left (action Q)
    (descDatum v n h h₁ L hN LD LD₁ Q)
    (isInvertible_externalTensorProduct _ _ _ _ LD.inv LD₁.inv)

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

