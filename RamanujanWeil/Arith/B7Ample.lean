import RamanujanWeil.Arith.B7Descend
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.DegreePositiveSection
import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
import StacksFrontier.AlgebraicGeometry.Picard.CurvePicardDegree
import StacksFrontier.AlgebraicGeometry.Properties.AmpleExternalTensorProduct

/-!
# B7 — ampleness of `𝒪(N·O)` on `J_W`

The line bundle `L` with a section of divisor `D_J = (N·O) ∘ ι` has degree `N`
(`divisorClass_sectionDivisor`, `picardDegree_divisorClass`), so it is ample for `N ≥ 1`
([Stacks, Tag 0B5X]).
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 Stacks.Zeta

open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]
  (S : Jac.JacSite W₀)

lemma deg_DJ (N : ℕ) : deg (DJ W₀ S N) = N := by
  rw [DJ, deg_pullDiv₂, deg_DO]

/-- **The degree of `L` is `N`.** -/
theorem curveDegree_LD {N : ℕ} (LD : LineWithDivisor S.J.hom (DJ W₀ S N)) :
    @invertibleCurveDegree (AlgebraicClosure K) _ S.J.left S.J.hom _
      (Stacks.Zeta.topologicalKrullDim_le_one S.J.hom) LD.L LD.inv = N := by
  have h1 := divisorClass_sectionDivisor S.J.hom LD.L LD.s LD.hs LD.inv
  rw [LD.div] at h1
  have h2 := picardDegree_divisorClass S.J.hom (DJ W₀ S N)
  rw [h1] at h2
  have h3 := Stacks.Picard.picardDegreeFun_picardClass S.J.hom
    (Stacks.Zeta.topologicalKrullDim_le_one S.J.hom) LD.L LD.inv
  rw [← h3]
  refine h2.trans ?_
  exact_mod_cast deg_DJ W₀ S N

/-- **`L` is ample for `N ≥ 1`.** -/
theorem isAmple_LD {N : ℕ} (hN : 1 ≤ N) (LD : LineWithDivisor S.J.hom (DJ W₀ S N)) :
    Stacks.Ample.IsAmple S.J.left LD.L := by
  haveI : Stacks.Ample.IsInvertibleModule S.J.left LD.L := LD.inv
  rw [Stacks.AmpleBridge.isAmple_iff_isAmple]
  refine isAmple_of_invertibleCurveDegree_pos_of_isCurve (AlgebraicClosure K) S.J.hom
    (Stacks.Zeta.topologicalKrullDim_le_one S.J.hom) LD.L ?_
  have := curveDegree_LD W₀ S LD
  omega

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

