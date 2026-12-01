import RamanujanWeil.Arith.TAlbR3_A5
import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.AbelJacobi
import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.DegreeComponents
import StacksFrontier.AlgebraicGeometry.PicardScheme.PicardSequenceSplitExact.SplittingExactness

/-!
# Leaf A6 (ThetaAlbanese): the Mumford class has degree-zero fibres

Let `X` be a smooth projective geometrically irreducible curve over `k` with a rational point `σ`
whose Picard functor is representable, `B` a commutative proper group scheme over `k` whose
underlying space is (pre)connected, `L₀` an invertible module on `B` and `u : X ⟶ B`. Then the
Mumford class `Λ = B(u ∘ pr_X, pr_B)` on `X ×_k B` (leaf A5) has degree zero on every fibre
over `B`.

Proof: the fibre degree is locally constant on `B` (`isLocallyConstant_fibreDegree`) and `B` is
preconnected, so it suffices to compute it after restricting along the constant endomorphism
`c = (B → Spec k → B, e)` of `B`. That restriction is `B(u ∘ pr_X, 0) = -Q(0)`, and `Q(0)` is
pulled back from the base `B` along `X ×_k B ⟶ B`, so it dies in the Picard functor
(`toPicardFunctorHom_schemePullbackClass_baseChangeProj`), hence has fibre degree `0`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.TAlbR4

open Stacks.PicardFunctor RamanujanWeil.Arith.TAlb2 RamanujanWeil.Arith.TAlbR3

variable {k : Type u} [Field k] (S : BigFppfSite.{u}) {X : Scheme.{u}} (hX : S.Contains X)
  (hk : S.Contains (Spec (.of k))) (f : S.obj hX ⟶ S.obj hk)
  [IsCurve k (S.inclusion.map f)] [GeometricallyIrreducible (S.inclusion.map f)]
  [Smooth (S.inclusion.map f)] [IsProper (S.inclusion.map f)]
  [IsProjectiveVariety k (S.inclusion.map f)]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ S.inclusion.map f = 𝟙 _)
  [(picardFunctor S hX hk f).IsRepresentable]
  (B : Over (Spec (.of k))) [IsProper B.hom] [GrpObj B] [IsCommMonObj B]
  (L₀ : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
  (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)
  (uB : curveOver S hX hk f ⟶ B)

/-- The constant endomorphism `B ⟶ Spec k ⟶ B` (through the identity), as an endomorphism of
the site object `siteOver S hk B`. -/
def constEnd : siteOver S hk B ⟶ siteOver S hk B :=
  (fullyFaithful_overPost_bigFppfInclusion S (Spec (.of k)) hk).preimage
    ((siteOverIso S hk B).hom ≫ (1 : B ⟶ B) ≫ (siteOverIso S hk B).inv)

theorem constEnd_post :
    (Over.post (X := S.obj hk) S.inclusion).map (constEnd S hk B) ≫ (siteOverIso S hk B).hom =
      1 := by
  rw [constEnd, Functor.FullyFaithful.map_preimage]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact MonObj.comp_one _

/-- `B(a, 0) = -Q(0)` and `Q(0)` on `X ×_k T` is pulled back from `T`, so `B(a, 0)` dies in the
Picard functor. -/
theorem toPicardFunctorHom_cubeBilin_one (T : BigFppfOver S (Spec (.of k)) hk)
    (a : Additive (curveOver S hX hk f ⊗ (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B)) :
    toPicardFunctorHom S hX hk f T
      (Stacks.QuadraticMap.cubeBilin (classQ B L₀ hL) a
        (Additive.ofMul (snd (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj T) ≫
          (1 : (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B)))) = 0 := by
  have hQ : Stacks.Picard.schemePullbackClass
      (snd (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj T)).left
      (classQ B L₀ hL (Additive.ofMul (1 : (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B))) =
      classQ B L₀ hL
        (Additive.ofMul (snd (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj T) ≫
          (1 : (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B))) :=
    schemePullbackClass_classQ B L₀ hL _ _
  have h0 : (Additive.ofMul (snd (curveOver S hX hk f)
      ((Over.post (X := S.obj hk) S.inclusion).obj T) ≫
        (1 : (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B)) :
      Additive (curveOver S hX hk f ⊗ (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B)) = 0 := by
    rw [MonObj.comp_one]
    rfl
  have e : Stacks.QuadraticMap.cubeBilin (classQ B L₀ hL) a
      (Additive.ofMul (snd (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj T) ≫
        (1 : (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B))) =
      -Stacks.Picard.schemePullbackClass
        (snd (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj T)).left
        (classQ B L₀ hL (Additive.ofMul (1 : (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B))) := by
    simp only [Stacks.QuadraticMap.cubeBilin]
    rw [← hQ, h0, add_zero, sub_self, zero_sub]
  refine (congrArg (toPicardFunctorHom S hX hk f T) e).trans ?_
  refine (map_neg (toPicardFunctorHom S hX hk f T) _).trans ?_
  exact (congrArg Neg.neg
    (toPicardFunctorHom_schemePullbackClass_baseChangeProj S hX hk f T _)).trans neg_zero

/-- The restriction of the Mumford class along the constant endomorphism dies in the Picard
functor. -/
theorem toPicardFunctorHom_picardMap_constEnd :
    toPicardFunctorHom S hX hk f (siteOver S hk B)
      (picardMap S hX hk f (constEnd S hk B) (mumfordClass S hX hk f B L₀ hL uB)) = 0 := by
  rw [picardMap_mumfordClass, constEnd_post]
  exact toPicardFunctorHom_cubeBilin_one S hX hk f B L₀ hL _ _

/-- **Leaf A6 (`hasDegreeZero_mumfordClass`).** -/
theorem hasDegreeZero_mumfordClass [PreconnectedSpace B.left] :
    HasDegreeZero S hX hk f σ hσ (siteOver S hk B) (mumfordClass S hX hk f B L₀ hL uB) := by
  have := isSeparated_of_isCurve S hX hk f
  have := isNoetherian_of_isCurve S hX hk f
  obtain ⟨U, hU, hUaff⟩ := Stacks.TwoAffineCech.exists_cover_isAffineOpen X
    (topologicalKrullDim_le_one_of_isCurve S hX hk f)
  have hlc := isLocallyConstant_fibreDegree S hX hk f σ hσ
    (isIso_baseChangeProj_c_of_isCurve S hX hk f σ hσ) U hU hUaff (siteOver S hk B)
    (toPicardFunctorHom S hX hk f _ (mumfordClass S hX hk f B L₀ hL uB))
  have : PreconnectedSpace
      ((BigFppfOver.toScheme S (Spec (.of k)) hk).obj (siteOver S hk B)) :=
    ‹PreconnectedSpace B.left›
  intro t
  show fibreDegree S hX hk f σ hσ (isIso_baseChangeProj_c_of_isCurve S hX hk f σ hσ) _
    (toPicardFunctorHom S hX hk f _ (mumfordClass S hX hk f B L₀ hL uB)) t = 0
  rw [hlc.apply_eq_of_preconnectedSpace t (S.inclusion.map (constEnd S hk B).left t),
    ← fibreDegree_map S hX hk f σ hσ (isIso_baseChangeProj_c_of_isCurve S hX hk f σ hσ)
      (constEnd S hk B) _ t]
  have key : (picardFunctor S hX hk f).map (constEnd S hk B).op
      (toPicardFunctorHom S hX hk f _ (mumfordClass S hX hk f B L₀ hL uB)) = 0 :=
    (toPicardFunctor_app_naturality S hX hk f (constEnd S hk B)
      (mumfordClass S hX hk f B L₀ hL uB)).symm.trans
      (toPicardFunctorHom_picardMap_constEnd S hX hk f B L₀ hL uB)
  exact (congrArg (fun ξ => fibreDegree S hX hk f σ hσ
    (isIso_baseChangeProj_c_of_isCurve S hX hk f σ hσ) (siteOver S hk B) ξ t) key).trans
    (sub_self _)

end RamanujanWeil.Arith.TAlbR4
