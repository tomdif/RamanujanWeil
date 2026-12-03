import RamanujanWeil.Arith.TAlbR6_A10
import RamanujanWeil.Arith.TAlbR4_A6
import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.PicardCurveRepresentable

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

/-!
# Leaf A10 (ThetaAlbanese), round 7: G1 reduced to `deg (ι⁻¹)^*L₀ = 2`, instances discharged

Convention of `TAlbR6_A10`: `D(a, b) = ι b · u(a)⁻¹`, family over the second factor `b`.

Proved (standard axioms):
* `curveFibreDegree_picardMap'`, `curveFibreDegree_eq_of_preconnected`, `curveFibreDegree_sub`:
  fibre degrees are natural, constant on a preconnected base, additive.
* `familyE`: the class of `E(a, c) = c · (ι a)⁻¹` on `X ×_K̄ B` over the site object `B` (A3);
  `picardMap_shiftMap_familyE`: `Q(D) = (1 × w)^* E` with `w(b) = ι b · ι σ`;
  `picardMap_unitMap_familyE`: the restriction of `E` to `c = 1` is `Q(ι⁻¹)`.
* `curveFibreDegree_classQD`, `hasDegreeZero_residualClass` (**G1**): if `deg (ι⁻¹)^* L₀ = 2`
  (`InvCurveDegreeTwo`) and `B` is preconnected, every fibre of `Q(D)` has degree `2`, hence the
  residual `Q(D) − [Δ] − [{σ} × X]` has degree-zero fibres.
* `isCurve_f` … `projVar_f`, and in `differenceMapDivisor_of_invDegree_of_points` the instances
  `IsReduced`, `LocallyOfFiniteType`, `(picardFunctor …).IsRepresentable` (Stacks 0B9Z),
  `IsProper B.hom`, `PreconnectedSpace B.left` are all derived from the theta-curve data `T`, `hf`
  and `IsAbelianVariety B`.

Still missing (precise):
* (G1′) `InvCurveDegreeTwo T S hX hk f hf L₀ hL`: the fibre degree over `Spec K̄` of
  `classQ B L₀ hL (ofMul (fst ≫ inclOver)⁻¹)` is `2`, i.e. `deg((inv_B ∘ ι)^* L₀) = deg(ι^* L₀)`
  (`[-1]^*Θ · Θ = Θ · Θ`). A9 gives `deg ι^*L₀ = 2`; the `[-1]`-invariance of the degree needs
  `[-1]^*L₀ ⊗ L₀⁻¹ ∈ Pic⁰(B)` (or the hyperelliptic involution of `X`), which is not in the library.
* (G2) `∀ g : baseObj S hk ⟶ curveObj S hX hk f, picardMap S hX hk f g (residualClass …) = 0`.
-/

universe u

noncomputable section

namespace RamanujanWeil.Arith.TAlbR7

open Stacks.PicardFunctor RamanujanWeil.Arith.TAlb2 RamanujanWeil.Arith.TAlbR3
  RamanujanWeil.Arith.TAlbR2 RamanujanWeil.Arith.TAlbR6

section FibreDegree

variable {k : Type u} [Field k] (S : BigFppfSite.{u}) {X : Scheme.{u}} (hX : S.Contains X)
  (hk : S.Contains (Spec (.of k))) (f : S.obj hX ⟶ S.obj hk)
  [IsCurve k (S.inclusion.map f)] [GeometricallyIrreducible (S.inclusion.map f)]
  [Smooth (S.inclusion.map f)] [IsProper (S.inclusion.map f)]
  [IsProjectiveVariety k (S.inclusion.map f)]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ S.inclusion.map f = 𝟙 _)

/-- The fibre degree of a pulled-back class at `t` is the fibre degree at the image of `t`. -/
theorem curveFibreDegree_picardMap' {T T' : BigFppfOver S (Spec (.of k)) hk} (g : T' ⟶ T)
    (x : picardAt S hX hk f T) (t : (BigFppfOver.toScheme S (Spec (.of k)) hk).obj T') :
    curveFibreDegree S hX hk f σ hσ T'
        (toPicardFunctorHom S hX hk f T' (picardMap S hX hk f g x)) t =
      curveFibreDegree S hX hk f σ hσ T (toPicardFunctorHom S hX hk f T x)
        (S.inclusion.map g.left t) := by
  rw [← picardFunctor_map_toPicardFunctorHom]
  exact fibreDegree_map S hX hk f σ hσ _ g _ t

/-- On a preconnected test scheme the fibre degree is constant. -/
theorem curveFibreDegree_eq_of_preconnected (T : BigFppfOver S (Spec (.of k)) hk)
    [PreconnectedSpace ((BigFppfOver.toScheme S (Spec (.of k)) hk).obj T)]
    (ξ : (picardFunctor S hX hk f).obj (Opposite.op T))
    (t t' : (BigFppfOver.toScheme S (Spec (.of k)) hk).obj T) :
    curveFibreDegree S hX hk f σ hσ T ξ t = curveFibreDegree S hX hk f σ hσ T ξ t' := by
  have := isSeparated_of_isCurve S hX hk f
  have := isNoetherian_of_isCurve S hX hk f
  obtain ⟨U, hU, hUaff⟩ := Stacks.TwoAffineCech.exists_cover_isAffineOpen X
    (topologicalKrullDim_le_one_of_isCurve S hX hk f)
  exact (isLocallyConstant_fibreDegree S hX hk f σ hσ _ U hU hUaff T ξ).apply_eq_of_preconnectedSpace
    t t'

/-- Fibre degree of a difference. -/
theorem curveFibreDegree_sub (T : BigFppfOver S (Spec (.of k)) hk) (x y : picardAt S hX hk f T)
    (t : (BigFppfOver.toScheme S (Spec (.of k)) hk).obj T) :
    curveFibreDegree S hX hk f σ hσ T (toPicardFunctorHom S hX hk f T (x - y)) t =
      curveFibreDegree S hX hk f σ hσ T (toPicardFunctorHom S hX hk f T x) t -
        curveFibreDegree S hX hk f σ hσ T (toPicardFunctorHom S hX hk f T y) t := by
  have h := fibreDegree_add S hX hk f σ hσ (isIso_baseChangeProj_c_of_isCurve S hX hk f σ hσ) T
    (toPicardFunctorHom S hX hk f T (x - y)) (toPicardFunctorHom S hX hk f T y) t
  rw [← map_add, sub_add_cancel] at h
  simp only [curveFibreDegree]
  rw [h]
  ring

end FibreDegree

section GenericKey

variable {S₀ : Scheme.{u}} {C B : Over S₀} [GrpObj B] [IsCommMonObj B]

/-- `ι b · ι σ · (ι a)⁻¹ = ι b · u(a)⁻¹`, `u = ι · (ι σ)⁻¹`. -/
theorem shift_mul_inv_eq_diffMap (i : C ⟶ B) (x : 𝟙_ (Over S₀) ⟶ B) :
    snd C C ≫ (i * (toUnit C ≫ x)) * (fst C C ≫ i)⁻¹ = diffMap i x := by
  rw [diffMap, pointedMap, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
    ← Category.assoc (snd C C), ← Category.assoc (fst C C),
    toUnit_unique (snd C C ≫ toUnit C) (fst C C ≫ toUnit C)]
  simp only [_root_.mul_inv_rev, _root_.inv_inv, _root_.mul_assoc, _root_.mul_comm,
    _root_.mul_left_comm]

end GenericKey

section Theta

open RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

variable {K : Type u} [Field K]
  {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B] [IsCommMonObj B] [IsProper B.hom]
  (T : ThetaCurveGeom B)
  (S : BigFppfSite.{u}) (hX : S.Contains T.X)
  (hk : S.Contains (Spec (.of (AlgebraicClosure K)))) (f : S.obj hX ⟶ S.obj hk)
  (hf : S.inclusion.map f = T.incl ≫ B.hom)
  (L₀ : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
  (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)

/-- The site map `w : X ⟶ B`, `b ↦ ι b · ι σ`. -/
def shiftMap : curveObj S hX hk f ⟶ siteOver S hk B :=
  (fullyFaithful_overPost_bigFppfInclusion S (Spec (.of (AlgebraicClosure K))) hk).preimage
    ((inclOver T S hX hk f hf * (toUnit _ ≫ basePt T)) ≫ (siteOverIso S hk B).inv)

theorem shiftMap_post :
    (Over.post (X := S.obj hk) S.inclusion).map (shiftMap T S hX hk f hf) ≫
      (siteOverIso S hk B).hom = inclOver T S hX hk f hf * (toUnit _ ≫ basePt T) := by
  rw [shiftMap, Functor.FullyFaithful.map_preimage, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The unit point `Spec K̄ ⟶ B` as a site map. -/
def unitMap : baseObj S hk ⟶ siteOver S hk B :=
  (fullyFaithful_overPost_bigFppfInclusion S (Spec (.of (AlgebraicClosure K))) hk).preimage
    ((1 : (Over.post (X := S.obj hk) S.inclusion).obj (baseObj S hk) ⟶ B) ≫
      (siteOverIso S hk B).inv)

theorem unitMap_post :
    (Over.post (X := S.obj hk) S.inclusion).map (unitMap (B := B) S hk) ≫
      (siteOverIso S hk B).hom = 1 := by
  rw [unitMap, Functor.FullyFaithful.map_preimage, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The family `E(a, c) = c · (ι a)⁻¹` on `X ×_K̄ B`, as a class over the site object `B`. -/
abbrev familyE : picardAt S hX hk f (siteOver S hk B) :=
  classQ B L₀ hL (Additive.ofMul
    (snd (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj (siteOver S hk B)) ≫
        (siteOverIso S hk B).hom *
      (fst (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj
        (siteOver S hk B)) ≫ inclOver T S hX hk f hf)⁻¹))

theorem picardMap_familyE {T' : BigFppfOver S (Spec (.of (AlgebraicClosure K))) hk}
    (g : T' ⟶ siteOver S hk B) :
    picardMap S hX hk f g (familyE T S hX hk f hf L₀ hL) =
      classQ B L₀ hL (Additive.ofMul
        (snd (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj T') ≫
            ((Over.post (X := S.obj hk) S.inclusion).map g ≫ (siteOverIso S hk B).hom) *
          (fst (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj T') ≫
            inclOver T S hX hk f hf)⁻¹)) := by
  rw [picardMap, baseChangeMap_eq_lift]
  refine (schemePullbackClass_classQ B L₀ hL _ _).trans ?_
  congr 2
  change lift _ _ ≫ (_ * _ : curveOver S hX hk f ⊗
    (Over.post (X := S.obj hk) S.inclusion).obj (siteOver S hk B) ⟶ B) = _
  rw [MonObj.comp_mul, GrpObj.comp_inv, lift_snd_assoc, lift_fst_assoc, Category.assoc]

theorem picardMap_unitMap_familyE :
    picardMap S hX hk f (unitMap S hk) (familyE T S hX hk f hf L₀ hL) =
      classQ B L₀ hL (Additive.ofMul
        (fst (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj (baseObj S hk)) ≫
          inclOver T S hX hk f hf)⁻¹) := by
  rw [picardMap_familyE, unitMap_post, MonObj.comp_one]
  congr 2
  exact _root_.one_mul _

theorem picardMap_shiftMap_familyE :
    picardMap S hX hk f (shiftMap T S hX hk f hf) (familyE T S hX hk f hf L₀ hL) =
      classQD T S hX hk f hf L₀ hL := by
  rw [picardMap_familyE]
  congr 2
  exact (congrArg (fun φ : curveOver S hX hk f ⟶ B => snd (curveOver S hX hk f) (curveOver S hX hk f) ≫ φ *
      (fst (curveOver S hX hk f) (curveOver S hX hk f) ≫ inclOver T S hX hk f hf)⁻¹)
      (shiftMap_post T S hX hk f hf)).trans
    (shift_mul_inv_eq_diffMap (inclOver T S hX hk f hf) (basePt T))


section G1

variable [Fintype K] [IsCurve (AlgebraicClosure K) (S.inclusion.map f)]
  [GeometricallyIrreducible (S.inclusion.map f)] [Smooth (S.inclusion.map f)]
  [IsProper (S.inclusion.map f)] [IsProjectiveVariety (AlgebraicClosure K) (S.inclusion.map f)]
  [(picardFunctor S hX hk f).IsRepresentable]

omit [IsCommMonObj B] [IsProper B.hom] [Fintype K] [(picardFunctor S hX hk f).IsRepresentable] in
/-- **The missing input of G1 (`[-1]^*Θ · Θ = Θ · Θ`), in fibre-degree form.** The class of
`(ι⁻¹)^* L₀` on `X = X ×_K̄ Spec K̄` (`ι⁻¹ = inv_B ∘ ι`) has degree `2`, i.e. the degree of
`L₀` on the curve `-X ⊂ B` equals its degree `2` on `X` (leaf A9). -/
def InvCurveDegreeTwo : Prop :=
  ∀ t, curveFibreDegree S hX hk f T.σ (hσf T S hX hk f hf) (baseObj S hk)
    (toPicardFunctorHom S hX hk f (baseObj S hk) (classQ B L₀ hL (Additive.ofMul
      (fst (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj (baseObj S hk)) ≫
        inclOver T S hX hk f hf)⁻¹))) t = 2

omit [(picardFunctor S hX hk f).IsRepresentable] in
/-- **G1 (fibre degree 2 of `D^* L₀`), modulo `InvCurveDegreeTwo`.** `D = E ∘ (1 × w)` with
`E(a, c) = c · (ι a)⁻¹` on `X × B` and `w(b) = ι b · ι σ`; the fibre degree of `E` is constant on
the preconnected `B`, and at `c = 1` it is the degree of `(ι⁻¹)^* L₀`. -/
theorem curveFibreDegree_classQD [PreconnectedSpace B.left]
    (hinv : InvCurveDegreeTwo T S hX hk f hf L₀ hL)
    (t : (BigFppfOver.toScheme S (Spec (.of (AlgebraicClosure K))) hk).obj (curveObj S hX hk f)) :
    curveFibreDegree S hX hk f T.σ (hσf T S hX hk f hf) (curveObj S hX hk f)
      (toPicardFunctorHom S hX hk f _ (classQD T S hX hk f hf L₀ hL)) t = 2 := by
  have : PreconnectedSpace ((BigFppfOver.toScheme S (Spec (.of (AlgebraicClosure K))) hk).obj
      (siteOver S hk B)) := ‹PreconnectedSpace B.left›
  have t₀ : (BigFppfOver.toScheme S (Spec (.of (AlgebraicClosure K))) hk).obj (baseObj S hk) :=
    IsLocalRing.closedPoint (AlgebraicClosure K)
  rw [← picardMap_shiftMap_familyE, curveFibreDegree_picardMap',
    curveFibreDegree_eq_of_preconnected S hX hk f T.σ (hσf T S hX hk f hf) (siteOver S hk B) _ _
      (S.inclusion.map (unitMap (B := B) S hk).left t₀),
    ← curveFibreDegree_picardMap', picardMap_unitMap_familyE]
  exact hinv t₀

omit [(picardFunctor S hX hk f).IsRepresentable] in
/-- **G1: the residual class has degree-zero fibres** (modulo `InvCurveDegreeTwo`). -/
theorem hasDegreeZero_residualClass [PreconnectedSpace B.left]
    (hinv : InvCurveDegreeTwo T S hX hk f hf L₀ hL) :
    HasDegreeZero S hX hk f T.σ (hσf T S hX hk f hf) (curveObj S hX hk f)
      (residualClass T S hX hk f hf L₀ hL) := by
  intro t
  show curveFibreDegree S hX hk f T.σ (hσf T S hX hk f hf) _
    (toPicardFunctorHom S hX hk f _ (residualClass T S hX hk f hf L₀ hL)) t = 0
  have h1 := curveFibreDegree_familyClass S hX hk f T.σ (hσf T S hX hk f hf) _
    (diagonalFamily S hX hk f) t
  have h2 := curveFibreDegree_familyClass S hX hk f T.σ (hσf T S hX hk f hf) _
    (constantFamily S hX hk f T.σ (hσf T S hX hk f hf)) t
  rw [residualClass, curveFibreDegree_sub, curveFibreDegree_sub,
    curveFibreDegree_classQD T S hX hk f hf L₀ hL hinv t]
  erw [h1, h2]
  norm_num

end G1

end Theta

section Final

open RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

variable {K : Type u} [Field K] [Fintype K]
  {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B] [IsCommMonObj B]
  [AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) B]
  (T : ThetaCurveGeom B)
  (S : BigFppfSite.{u}) (hX : S.Contains T.X)
  (hk : S.Contains (Spec (.of (AlgebraicClosure K)))) (f : S.obj hX ⟶ S.obj hk)
  (hf : S.inclusion.map f = T.incl ≫ B.hom)

include hf in
theorem isCurve_f : IsCurve (AlgebraicClosure K) (S.inclusion.map f) := by
  rw [hf]; exact T.isCurve
include hf in
theorem geomIrred_f : GeometricallyIrreducible (S.inclusion.map f) := by
  rw [hf]; exact T.geomIrred
include hf in
theorem smooth_f : Smooth (S.inclusion.map f) := by
  rw [hf]; exact T.smooth
include hf in
theorem proper_f : IsProper (S.inclusion.map f) := by
  rw [hf]; exact T.proper
include hf in
theorem projVar_f : IsProjectiveVariety (AlgebraicClosure K) (S.inclusion.map f) := by
  rw [hf]; exact T.projVar

variable (L₀ : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
  (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)

/-- **Leaf A10, all curve/instance hypotheses discharged from the theta-curve data**, modulo
(G1′) `InvCurveDegreeTwo` (`deg (ι⁻¹)^* L₀ = 2`) and (G2) the vanishing of the residual class
on every rational fibre. -/
theorem differenceMapDivisor_of_invDegree_of_points :
    letI := isCurve_f T S hX hk f hf
    letI := geomIrred_f T S hX hk f hf
    letI := smooth_f T S hX hk f hf
    letI := proper_f T S hX hk f hf
    letI := projVar_f T S hX hk f hf
    InvCurveDegreeTwo T S hX hk f hf L₀ hL →
    (∀ g : baseObj S hk ⟶ curveObj S hX hk f,
      picardMap S hX hk f g (residualClass T S hX hk f hf L₀ hL) = 0) →
    DifferenceMapDivisor T S hX hk f hf L₀ hL := by
  letI := isCurve_f T S hX hk f hf
  letI := geomIrred_f T S hX hk f hf
  letI := smooth_f T S hX hk f hf
  letI := proper_f T S hX hk f hf
  letI := projVar_f T S hX hk f hf
  intro hinv h0
  haveI := isRepresentable_picardFunctor_of_isSepClosed S hX hk f
  haveI : IsProper B.hom := inferInstance
  haveI : AlgebraicGeometry.IsIntegral B.left := GeometricallyIntegral.isIntegral_of_subsingleton B.hom
  haveI : AlgebraicGeometry.IsIntegral T.X := T.isCurve.toIsVariety.toIsIntegral
  haveI : IsReduced ((Over.post (X := S.obj hk) S.inclusion).obj (curveObj S hX hk f)).left :=
    inferInstanceAs (IsReduced T.X)
  haveI : LocallyOfFiniteType
      ((Over.post (X := S.obj hk) S.inclusion).obj (curveObj S hX hk f)).hom :=
    inferInstanceAs (LocallyOfFiniteType (S.inclusion.map f))
  exact differenceMapDivisor_of_fibres T S hX hk f hf L₀ hL
    (hasDegreeZero_residualClass T S hX hk f hf L₀ hL hinv) h0

end Final

end RamanujanWeil.Arith.TAlbR7

