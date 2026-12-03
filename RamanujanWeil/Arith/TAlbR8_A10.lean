import RamanujanWeil.Arith.TAlbR7_A10

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

/-!
# Leaf A10 (ThetaAlbanese), round 8: `InvCurveDegreeTwo` eliminated; A10 ⇐ G2 alone

Convention of `TAlbR6_A10`: `D(a, b) = ι b · u(a)⁻¹`, family over the second factor `b`.

Proved (standard axioms):
* `hasDegreeZero_residualClass_of_point`: if the residual `Q(D) − [Δ] − [{σ} × X]` vanishes on
  ONE rational fibre, all its fibres have degree `0` (fibre degree is constant on the irreducible
  base `X`). So `InvCurveDegreeTwo` (G1′) is no longer a hypothesis of A10.
* `differenceMapDivisor_of_points`: A10 ⇐ G2 (vanishing on every rational fibre), nothing else.
* `overHom_ext_of_points_mem`, `exists_eq_schemePullbackClass_of_points_mem`, `exists_point_mem`:
  seesaw at the rational points of a dense locally closed subset.
* `differenceMapDivisor_of_points_mem`: A10 ⇐ G2 on the rational fibres over ANY nonempty open
  `U ⊆ X` (so the degenerate fibres `b = σ`, `b = ι_hyp σ` can be dropped).
* (`TAlbR8_DegZero`) `nonempty_iso_unit_of_invertibleCurveDegree_eq_zero`: a degree-`0`
  invertible sheaf with a nonzero section on an integral proper curve is trivial.

Still missing for G2 at a rational `b` in a nonempty open `U` (with the A1 data
`s₀ : Γ(L₀, ⊤)`, `j : T.X ≅ (zeroScheme B.left L₀ s₀).subscheme`, `hj : T.incl = j.hom ≫ ι`):
* (G1′) `InvCurveDegreeTwo T S hX hk f hf L₀ hL` — needed even here: it is what makes
  `deg D_b^* L₀ = 2` (`TAlbR7.curveFibreDegree_classQD`); without it only `deg ≥ 2` follows from
  the two zeros. Needs `[-1]^*L₀ ⊗ L₀⁻¹ ∈ Pic⁰(B)` or the symmetry `Θ = κ − Θ`; not in library.
* (G2a, genericity) for `b` in some nonempty open `U`, `D_b^* s₀ ≠ 0` on `X`, i.e. the curve
  `ι b · ι σ · (ι ·)⁻¹` is not contained in `Θ = ι(X)`. Needs `X − X ⊄ X − ι σ`
  (X not a translate of a 1-dim subgroup, genus 2 ≠ 1); not in library.
* (G2b, fibre identification) `picardMap g (diagP …)` and `picardMap g (constP …)` are the
  classes of `𝒪(b)` and `𝒪(σ)` on `X` (library: `Stacks.Divisors.schemePullbackClass_picardClass_of_eq_comap`
  plus base change of `pointIdeal`).
* (G2c, ideal arithmetic) for `b ≠ σ`: `zeroScheme (D_b^* s₀) ≤ I_b * I_σ`, so `D_b^* s₀`
  factors through a nonzero section of `D_b^* L₀ ⊗ 𝒪(−b−σ)`; then G1′ + `TAlbR8_DegZero` give
  triviality, i.e. G2 at `b`.
-/

universe u

noncomputable section

namespace RamanujanWeil.Arith.TAlbR8

open Stacks.PicardFunctor RamanujanWeil.Arith.TAlb2 RamanujanWeil.Arith.TAlbR3
  RamanujanWeil.Arith.TAlbR2 RamanujanWeil.Arith.TAlbR6 RamanujanWeil.Arith.TAlbR7


section DenseSeesaw

/-- **Morphisms of reduced `k`-schemes locally of finite type agree when they agree on the
`k`-points of a dense locally closed subset** (`k` algebraically closed, target separated). -/
theorem overHom_ext_of_points_mem {k : Type u} [Field k] [IsAlgClosed k]
    {X Y : Over (Spec (.of k))} [IsReduced X.left]
    [LocallyOfFiniteType X.hom] [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] (f g : X ⟶ Y)
    (U : Set X.left) (hU : IsLocallyClosed U) (hd : Dense U)
    (h : ∀ p : 𝟙_ (Over (Spec (.of k))) ⟶ X, p.left (IsLocalRing.closedPoint k) ∈ U →
      p ≫ f = p ≫ g) : f = g := by
  have hwf : f.left ≫ Y.hom = X.hom := Over.w f
  have : LocallyOfFiniteType (f.left ≫ Y.hom) := hwf ▸ inferInstance
  refine Over.OverMorphism.ext (ext_of_apply_eq Y.hom U hU hd (fun x hxU hx => ?_)
    (hwf.trans (Over.w g).symm))
  have e := congrArg (fun r => r.left (IsLocalRing.closedPoint k))
    (h (Over.homMk (pointOfClosedPoint X.hom x hx)
      (by simpa using pointOfClosedPoint_comp X.hom x hx))
      (by convert hxU; exact pointOfClosedPoint_apply X.hom x hx _))
  simp only [Over.comp_left] at e
  rwa [← pointOfClosedPoint_apply X.hom x hx (IsLocalRing.closedPoint k)]

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 _)
  [(picardFunctor B hX hk f).IsRepresentable] [IsAlgClosed k]

/-- **Seesaw at the rational points of a dense locally closed subset.** A class of
`Pic(X ×_k T)` with degree-zero fibres whose pullback along every rational point of `T` lying in
a dense locally closed `U ⊆ T` is trivial is pulled back from `T`. -/
theorem exists_eq_schemePullbackClass_of_points_mem (T : BigFppfOver B (Spec (.of k)) hk)
    [IsReduced ((Over.post (X := B.obj hk) B.inclusion).obj T).left]
    [LocallyOfFiniteType ((Over.post (X := B.obj hk) B.inclusion).obj T).hom]
    (x : picardAt B hX hk f T) (hx : HasDegreeZero B hX hk f σ hσ T x)
    (U : Set ((Over.post (X := B.obj hk) B.inclusion).obj T).left) (hU : IsLocallyClosed U)
    (hd : Dense U)
    (h0 : ∀ g : baseObj B hk ⟶ T,
      ((Over.post (X := B.obj hk) B.inclusion).map g).left (IsLocalRing.closedPoint k) ∈ U →
        picardMap B hX hk f g x = 0) :
    ∃ N : Stacks.Picard.ofScheme ((BigFppfOver.toScheme B (Spec (.of k)) hk).obj T),
      Stacks.Picard.schemePullbackClass (baseChangeProj B hX hk f T) N = x := by
  have := isAbelianVariety_jacobian B hX hk f σ hσ
  have hcm : classifyingMap B hX hk f σ hσ T x hx =
      classifyingMap B hX hk f σ hσ T 0 (hasDegreeZero_zero B hX hk f σ hσ T) := by
    apply overHom_ext_of_points_mem _ _ U hU hd
    intro p hpU
    have hp : p.left ≫ B.inclusion.map T.hom = 𝟙 _ := Over.w p
    set g := baseObjHomOfSection B hk T p.left hp
    have hg : ((Over.post (X := B.obj hk) B.inclusion).map g).left = p.left :=
      B.inclusion.map_preimage (X := B.obj hk) (Y := T.left) p.left
    have e1 := classifyingMap_comp B hX hk f σ hσ g x hx
    have e2 := classifyingMap_comp B hX hk f σ hσ g 0 (hasDegreeZero_zero B hX hk f σ hσ T)
    have e3 : picardMap B hX hk f g x = picardMap B hX hk f g 0 := by
      rw [h0 g (by rw [hg]; exact hpU)]
      exact ((Stacks.Picard.schemePullbackClassHom (baseChangeMap B hX hk f g)).map_zero).symm
    have key : (Over.post (X := B.obj hk) B.inclusion).map g ≫
        classifyingMap B hX hk f σ hσ T x hx =
        (Over.post (X := B.obj hk) B.inclusion).map g ≫
        classifyingMap B hX hk f σ hσ T 0 (hasDegreeZero_zero B hX hk f σ hσ T) := by
      rw [e1, e2]
      congr 1
    apply Over.OverMorphism.ext
    have h := congrArg Over.Hom.left key
    simp only [Over.comp_left] at h ⊢
    rw [hg] at h
    exact h
  obtain ⟨N, hN⟩ := (classifyingMap_eq_classifyingMap_iff B hX hk f σ hσ T hx
    (hasDegreeZero_zero B hX hk f σ hσ T)).1 hcm
  exact ⟨N, hN.trans (sub_zero x)⟩

/-- A nonempty open subset of a test scheme locally of finite type over `k = k̄` contains the
image of a rational point. -/
theorem exists_point_mem {k : Type u} [Field k] [IsAlgClosed k] (B : BigFppfSite.{u})
    (hk : B.Contains (Spec (.of k))) (T : BigFppfOver B (Spec (.of k)) hk)
    [LocallyOfFiniteType ((Over.post (X := B.obj hk) B.inclusion).obj T).hom]
    (U : Set ((Over.post (X := B.obj hk) B.inclusion).obj T).left) (hUo : IsOpen U)
    (hUn : U.Nonempty) :
    ∃ g : baseObj B hk ⟶ T,
      ((Over.post (X := B.obj hk) B.inclusion).map g).left (IsLocalRing.closedPoint k) ∈ U := by
  haveI : JacobsonSpace (B.inclusion.obj (B.obj hk)) :=
    inferInstanceAs (JacobsonSpace (Spec (.of k)))
  haveI : JacobsonSpace ((Over.post (X := B.obj hk) B.inclusion).obj T).left :=
    LocallyOfFiniteType.jacobsonSpace ((Over.post (X := B.obj hk) B.inclusion).obj T).hom
  obtain ⟨x, hxU, hx⟩ := nonempty_inter_closedPoints hUn hUo.isLocallyClosed
  have hq := pointOfClosedPoint_comp ((Over.post (X := B.obj hk) B.inclusion).obj T).hom x hx
  refine ⟨baseObjHomOfSection B hk T _ hq, ?_⟩
  have hg : ((Over.post (X := B.obj hk) B.inclusion).map
      (baseObjHomOfSection B hk T _ hq)).left =
      pointOfClosedPoint ((Over.post (X := B.obj hk) B.inclusion).obj T).hom x hx :=
    B.inclusion.map_preimage (X := B.obj hk) (Y := T.left) _
  rw [hg]
  convert hxU
  exact pointOfClosedPoint_apply _ x hx _

end DenseSeesaw

section Theta

open RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

variable {K : Type u} [Field K]
  {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B] [IsCommMonObj B]
  (T : ThetaCurveGeom B)
  (S : BigFppfSite.{u}) (hX : S.Contains T.X)
  (hk : S.Contains (Spec (.of (AlgebraicClosure K)))) (f : S.obj hX ⟶ S.obj hk)
  (hf : S.inclusion.map f = T.incl ≫ B.hom)
  (L₀ : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
  (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)

/-- The rational point `σ` of the curve as a site map `Spec K̄ ⟶ X`. -/
abbrev sigmaPt : baseObj S hk ⟶ curveObj S hX hk f :=
  baseObjHomOfSection S hk (curveObj S hX hk f) T.σ (hσf T S hX hk f hf)

variable [IsCurve (AlgebraicClosure K) (S.inclusion.map f)]
  [GeometricallyIrreducible (S.inclusion.map f)] [Smooth (S.inclusion.map f)]
  [IsProper (S.inclusion.map f)] [IsProjectiveVariety (AlgebraicClosure K) (S.inclusion.map f)]

/-- The zero class has fibre degree `0`. -/
theorem curveFibreDegree_zero' (T' : BigFppfOver S (Spec (.of (AlgebraicClosure K))) hk) (t) :
    curveFibreDegree S hX hk f T.σ (hσf T S hX hk f hf) T'
      (toPicardFunctorHom S hX hk f T' 0) t = 0 := by
  rw [map_zero]
  exact sub_self _

/-- **G1 from one rational fibre.** If the residual class
`Q(D) − [Δ] − [{σ} × X]` vanishes on a single rational fibre `X × {b₀}`, then every fibre of it
has degree `0` (the base `X` is irreducible, so the fibre degree is constant). In particular the
input `InvCurveDegreeTwo` of `TAlbR7` is not needed. -/
theorem hasDegreeZero_residualClass_of_point (g₀ : baseObj S hk ⟶ curveObj S hX hk f)
    (h₀ : picardMap S hX hk f g₀ (residualClass T S hX hk f hf L₀ hL) = 0) :
    HasDegreeZero S hX hk f T.σ (hσf T S hX hk f hf) (curveObj S hX hk f)
      (residualClass T S hX hk f hf L₀ hL) := by
  haveI : AlgebraicGeometry.IsIntegral T.X := T.isCurve.toIsVariety.toIsIntegral
  haveI : PreconnectedSpace ((BigFppfOver.toScheme S (Spec (.of (AlgebraicClosure K))) hk).obj
      (curveObj S hX hk f)) := inferInstanceAs (PreconnectedSpace T.X)
  have t₀ : (BigFppfOver.toScheme S (Spec (.of (AlgebraicClosure K))) hk).obj (baseObj S hk) :=
    IsLocalRing.closedPoint (AlgebraicClosure K)
  intro t
  show curveFibreDegree S hX hk f T.σ (hσf T S hX hk f hf) _
    (toPicardFunctorHom S hX hk f _ (residualClass T S hX hk f hf L₀ hL)) t = 0
  rw [curveFibreDegree_eq_of_preconnected S hX hk f T.σ (hσf T S hX hk f hf) _ _ t
    (S.inclusion.map g₀.left t₀), ← curveFibreDegree_picardMap', h₀]
  exact curveFibreDegree_zero' T S hX hk f hf _ t₀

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
  (L₀ : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
  (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)

/-- **Leaf A10 modulo G2 only.** If the residual class `Q(D) − [Δ] − [{σ} × X]` restricts to `0`
on every rational fibre `X × {b}`, then `DifferenceMapDivisor` holds. -/
theorem differenceMapDivisor_of_points :
    letI := isCurve_f T S hX hk f hf
    letI := geomIrred_f T S hX hk f hf
    letI := smooth_f T S hX hk f hf
    letI := proper_f T S hX hk f hf
    letI := projVar_f T S hX hk f hf
    (∀ g : baseObj S hk ⟶ curveObj S hX hk f,
      picardMap S hX hk f g (residualClass T S hX hk f hf L₀ hL) = 0) →
    DifferenceMapDivisor T S hX hk f hf L₀ hL := by
  letI := isCurve_f T S hX hk f hf
  letI := geomIrred_f T S hX hk f hf
  letI := smooth_f T S hX hk f hf
  letI := proper_f T S hX hk f hf
  letI := projVar_f T S hX hk f hf
  intro h0
  haveI := isRepresentable_picardFunctor_of_isSepClosed S hX hk f
  haveI : AlgebraicGeometry.IsIntegral T.X := T.isCurve.toIsVariety.toIsIntegral
  haveI : IsReduced ((Over.post (X := S.obj hk) S.inclusion).obj (curveObj S hX hk f)).left :=
    inferInstanceAs (IsReduced T.X)
  haveI : LocallyOfFiniteType
      ((Over.post (X := S.obj hk) S.inclusion).obj (curveObj S hX hk f)).hom :=
    inferInstanceAs (LocallyOfFiniteType (S.inclusion.map f))
  exact differenceMapDivisor_of_fibres T S hX hk f hf L₀ hL
    (hasDegreeZero_residualClass_of_point T S hX hk f hf L₀ hL (sigmaPt T S hX hk f hf)
      (h0 _)) h0

/-- **Leaf A10 modulo G2 on a nonempty open set of fibres.** If the residual class
`Q(D) − [Δ] − [{σ} × X]` restricts to `0` on `X × {b}` for every rational point `b` in a
nonempty open `U ⊆ X`, then `DifferenceMapDivisor` holds. (The degenerate fibres `b = σ`,
`b = ι_hyp σ` can thus be discarded: closedness/density is built in.) Here `U` lives in the
underlying space of the curve object of the site, which is `T.X`. -/
theorem differenceMapDivisor_of_points_mem
    (U : Set ((Over.post (X := S.obj hk) S.inclusion).obj (curveObj S hX hk f)).left)
    (hUo : IsOpen U) (hUn : U.Nonempty) :
    letI := isCurve_f T S hX hk f hf
    letI := geomIrred_f T S hX hk f hf
    letI := smooth_f T S hX hk f hf
    letI := proper_f T S hX hk f hf
    letI := projVar_f T S hX hk f hf
    (∀ g : baseObj S hk ⟶ curveObj S hX hk f,
      ((Over.post (X := S.obj hk) S.inclusion).map g).left
          (IsLocalRing.closedPoint (AlgebraicClosure K)) ∈ U →
        picardMap S hX hk f g (residualClass T S hX hk f hf L₀ hL) = 0) →
    DifferenceMapDivisor T S hX hk f hf L₀ hL := by
  letI := isCurve_f T S hX hk f hf
  letI := geomIrred_f T S hX hk f hf
  letI := smooth_f T S hX hk f hf
  letI := proper_f T S hX hk f hf
  letI := projVar_f T S hX hk f hf
  intro h0
  haveI := isRepresentable_picardFunctor_of_isSepClosed S hX hk f
  haveI : AlgebraicGeometry.IsIntegral T.X := T.isCurve.toIsVariety.toIsIntegral
  haveI : IsReduced ((Over.post (X := S.obj hk) S.inclusion).obj (curveObj S hX hk f)).left :=
    inferInstanceAs (IsReduced T.X)
  haveI : IrreducibleSpace
      ((Over.post (X := S.obj hk) S.inclusion).obj (curveObj S hX hk f)).left :=
    inferInstanceAs (IrreducibleSpace T.X)
  haveI : LocallyOfFiniteType
      ((Over.post (X := S.obj hk) S.inclusion).obj (curveObj S hX hk f)).hom :=
    inferInstanceAs (LocallyOfFiniteType (S.inclusion.map f))
  obtain ⟨g₀, hg₀⟩ := exists_point_mem S hk (curveObj S hX hk f) U hUo hUn
  have hdeg := hasDegreeZero_residualClass_of_point T S hX hk f hf L₀ hL g₀ (h0 g₀ hg₀)
  obtain ⟨N, hN⟩ := exists_eq_schemePullbackClass_of_points_mem S hX hk f T.σ
    (hσf T S hX hk f hf) (curveObj S hX hk f) _ hdeg U hUo.isLocallyClosed (hUo.dense hUn) h0
  refine ⟨N, ?_⟩
  rw [hN, residualClass, sub_sub]
  exact (add_sub_cancel _ _).symm

end Final

end RamanujanWeil.Arith.TAlbR8
