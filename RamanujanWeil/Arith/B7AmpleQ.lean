import RamanujanWeil.Arith.B7Ample
import RamanujanWeil.Arith.DeuringG7AmpleDescent
import RamanujanWeil.Arith.DeuringG6AbVar
import RamanujanWeil.Arith.DeuringG7Prod

/-!
# B7 — ampleness of the descended module

`q^* N ≅ L ⊠ L'` is ample ([Stacks, Tag 0DNK] with `isAmple_LD`), so `N` is ample
([Stacks, Tag 0B5V] along the finite surjective quotient map).
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory WeierstrassCurve WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4
  RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G6

open scoped Classical

attribute [local instance] constModObj

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K] {W₀ W₁ : WeierstrassCurve K} [W₀.IsElliptic]
  [W₁.IsElliptic] {S : Jac.JacSite W₀} {S₁ : Jac.JacSite W₁} {N : ℕ} (hN : 1 ≤ N)
  (LD : LineWithDivisor S.J.hom (DJ W₀ S N)) (LD₁ : LineWithDivisor S₁.J.hom (DJ W₁ S₁ N))

include hN in
/-- **`L ⊠ L'` is ample.** -/
theorem isAmple_extTensor :
    haveI : Stacks.Ample.IsInvertibleModule S.J.left LD.L := LD.inv
    haveI : Stacks.Ample.IsInvertibleModule S₁.J.left LD₁.L := LD₁.inv
    Stacks.Ample.IsAmple (pullback S.J.hom S₁.J.hom)
      (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) := by
  haveI : Stacks.Ample.IsInvertibleModule S.J.left LD.L := LD.inv
  haveI : Stacks.Ample.IsInvertibleModule S₁.J.left LD₁.L := LD₁.inv
  exact Stacks.AmpleExternalTensor.isAmple_externalTensor S.J.hom S₁.J.hom LD.L LD₁.L
    (isAmple_LD W₀ S hN LD) (isAmple_LD W₁ S₁ hN LD₁)

include hN in
/-- **The descended module is ample.** -/
theorem isAmple_descended (H : Subgroup (𝟙_ (Over (Spec (.of (AlgebraicClosure K)))) ⟶ S.J ⊗ S₁.J))
    [Finite H] (Q : TranslationQuotient (constJ H)) (M : Q.B.left.Modules)
    (hM : Stacks.Ample.IsInvertibleModule Q.B.left M)
    (e : (Scheme.Modules.pullback Q.q.left).obj M ≅
      externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) :
    Stacks.Ample.IsAmple Q.B.left M := by
  haveI := hM
  haveI : Stacks.Ample.IsInvertibleModule S.J.left LD.L := LD.inv
  haveI : Stacks.Ample.IsInvertibleModule S₁.J.left LD₁.L := LD₁.inv
  haveI : IsAbelianVariety (AlgebraicClosure K) (S.J ⊗ S₁.J) := isAbelianVariety_tensor S.J S₁.J
  haveI : IsAbelianVariety (AlgebraicClosure K) Q.B := Q.isAbelianVariety
  haveI : IsFinite Q.q.left :=
    ((Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
      Q.q.left).mp Q.finiteLocallyFree).1
  haveI : Surjective Q.q.left := Q.surjective
  haveI : IsProper Q.B.hom := inferInstance
  haveI hext : Stacks.Ample.IsInvertibleModule (pullback S.J.hom S₁.J.hom)
      (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) :=
    isInvertible_externalTensorProduct _ _ _ _ LD.inv LD₁.inv
  have hA : Stacks.Ample.IsAmple (S.J ⊗ S₁.J).left ((Scheme.Modules.pullback Q.q.left).obj M) :=
    (Stacks.RelativeVeryAmple.isAmple_congr _ _ e.symm).mp (isAmple_extTensor hN LD LD₁)
  exact Stacks.AmpleFiniteSurjective.isAmple_of_isAmple_modulePullback Q.q.left M
    (AlgebraicClosure K) Q.B.hom hA

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

