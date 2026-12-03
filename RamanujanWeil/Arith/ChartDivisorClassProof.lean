import RamanujanWeil.Arith.DeuringG7PicBridgeJac
import RamanujanWeil.Arith.ChartPoints
import RamanujanWeil.Arith.ChartSpecClassGroup
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.ClosedPointClassGroupRestriction
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen

/-!
# `ChartDivisorClass`: the class-group bridge, proved

`ChartDivisorClass W₀` (`Arith/DeuringG7PicBridgeJac.lean`) asks for an additive map
`Cl(E_W) → Cl(k̄[E])` sending the class of the closed point of a section `s` to Mathlib's
`Point.toClass` of the corresponding point. It is the composite of

* restriction of divisor classes to the affine chart `Spec k̄[E] ⟶ E_W`
  (`ChartBaseChange.chartL`, an open immersion; Stacks' `closedPointClassGroupRestriction`), and
* the class map `Cl(Spec R) → Cl(R)` of the Dedekind domain `R = k̄[E]`
  (`ChartClassGroup.specClassMap`, `ChartDedekind.isDedekindDomain_of_isElliptic`).

On a section in the chart, the chart point is `Spec` of the evaluation `R → k̄` extending the
`K`-algebra map of the section (`ChartBaseChange.specMap_extendHom_chartL`); its ideal is
`⟨X − x₀, Y − y₀⟩` (`RamanujanWeil.ChartPoints.ker_extendHom`), whose class is `Point.toClass`
(`RamanujanWeil.ChartPoints.toClass_some_eq_mk0`). The zero section is off the chart and maps to `0`.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ModuliEllipticCurves AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
open RamanujanWeil.Ihara RamanujanWeil.Arith.Deuring.Geom RamanujanWeil.Arith.Deuring.Geom.G7
open RamanujanWeil.ChartBaseChange RamanujanWeil.ChartClassGroup RamanujanWeil.ChartPoints
open Stacks.EtaleCohomology
open scoped nonZeroDivisors

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]

/-- The chart ring `k̄[E]`. -/
abbrev RC : Type u := (W₀.baseChange (AlgebraicClosure K)).toAffine.CoordinateRing

instance : IsDedekindDomain (RC W₀) :=
  ChartDedekind.isDedekindDomain_of_isElliptic (W := (Wbar W₀))

/-- The chart `Spec k̄[E] ⟶ E_W`. -/
noncomputable abbrev jC : Spec (.of (RC W₀)) ⟶ Jac.Ew W₀ := chartL W₀ (AlgebraicClosure K)

instance : Nonempty (Spec (.of (RC W₀))) :=
  ⟨⟨⊥, by infer_instance⟩⟩

instance : Nonempty (⊤ : (Spec (.of (RC W₀))).Opens) :=
  ⟨⟨⟨⊥, by infer_instance⟩, trivial⟩⟩

/-- A nonempty open subscheme of a curve is a curve (as in Stacks'
`isCurve_comp_of_isOpenImmersion_of_nonempty`, whose module is not built here). -/
theorem isCurve_comp_openImmersion (k : Type u) [Field k] {U C : Scheme.{u}}
    (q : C ⟶ Spec (.of k)) [IsCurve k q] (j : U ⟶ C) [IsOpenImmersion j] [Nonempty U] :
    IsCurve k (j ≫ q) := by
  have : AlgebraicGeometry.IsIntegral C := IsCurve.toIsVariety.toIsIntegral (k := k) (f := q)
  have : AlgebraicGeometry.IsIntegral U := isIntegral_of_isOpenImmersion j
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian q
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace q
  have : AlgebraicGeometry.IsNoetherian C := ⟨⟩
  have hdim : topologicalKrullDim U = 1 := by
    rw [← IsCurve.topologicalKrullDim_eq_one q,
      topologicalKrullDim_eq_of_isOpen k C q (Set.range j.base) j.isOpenEmbedding.isOpen_range
        (Set.range_nonempty _)]
    exact IsHomeomorph.topologicalKrullDim_eq _
      (j.isOpenEmbedding.toIsEmbedding.toHomeomorph).isHomeomorph
  have : AlgebraicGeometry.IsIntegral ((𝟭 Scheme).obj U) := ‹AlgebraicGeometry.IsIntegral U›
  exact (isCurve_iff k _).2 ⟨IsVariety.mk, hdim⟩

instance isCurve_chart : IsCurve (AlgebraicClosure K) (jC W₀ ≫ Jac.gw W₀) :=
  isCurve_comp_openImmersion (AlgebraicClosure K) (Jac.gw W₀) (jC W₀)

lemma not_isField_RC : ¬ IsField (RC W₀) :=
  RamanujanWeil.ChartPoints.not_isField_coordinateRing (Wbar W₀)

instance : IsLocallyNoetherian (Jac.Ew W₀) :=
  (Stacks.EtaleCohomology.isNormal_isLocallyNoetherian_noetherianSpace_quasiSeparatedSpace_of_isCurve
    (Jac.gw W₀)).2.1

instance : TopologicalSpace.NoetherianSpace (Jac.Ew W₀) :=
  (Stacks.EtaleCohomology.isNormal_isLocallyNoetherian_noetherianSpace_quasiSeparatedSpace_of_isCurve
    (Jac.gw W₀)).2.2.1

/-- Restriction to the chart, then the class map of `k̄[E]`. -/
noncomputable def rho0 :
    curveClassGroup (Jac.gw W₀) →+ Additive (ClassGroup (RC W₀)) :=
  (specClassMap (not_isField_RC W₀)).comp
    (closedPointClassGroupRestriction (jC W₀ ≫ Jac.gw W₀) (Jac.gw W₀) (jC W₀))

/-- The restriction of `[y]` when `y` is the image of a chart point `x`. -/
lemma restriction_single_of_eq (x : closedPoints (Spec (.of (RC W₀)))) (y : closedPoints (Jac.Ew W₀))
    (hxy : closedPointsMapOfOpenImmersion (jC W₀ ≫ Jac.gw W₀) (Jac.gw W₀) (jC W₀) x = y) :
    closedPointDivisorRestriction (jC W₀ ≫ Jac.gw W₀) (Jac.gw W₀) (jC W₀) (Finsupp.single y 1) =
      Finsupp.single x 1 := by
  classical
  ext z
  rw [closedPointDivisorRestriction_apply, Finsupp.single_apply, Finsupp.single_apply]
  congr 1
  apply propext
  rw [← hxy]
  exact ⟨fun h => injective_closedPointsMapOfOpenImmersion _ _ _ h,
    fun h => congrArg _ h⟩

/-- The restriction of `[y]` when `y` is off the chart. -/
lemma restriction_single_of_not_mem (y : closedPoints (Jac.Ew W₀))
    (hy : ∀ x, closedPointsMapOfOpenImmersion (jC W₀ ≫ Jac.gw W₀) (Jac.gw W₀) (jC W₀) x ≠ y) :
    closedPointDivisorRestriction (jC W₀ ≫ Jac.gw W₀) (Jac.gw W₀) (jC W₀) (Finsupp.single y 1) =
      0 := by
  classical
  ext z
  rw [closedPointDivisorRestriction_apply, Finsupp.single_apply,
    if_neg (fun h => hy z h.symm)]
  rfl

/-- The first projection of a chart point lies in `D₊(z)`. -/
lemma fst_chart_mem (x : Spec (.of (RC W₀))) :
    (pullback.fst (projectionOf W₀) (Stacks.Frobenius.specAlgebraMap K (AlgebraicClosure K))).base
      ((jC W₀).base x) ∈ chartOpen W₀ := by
  rw [← Scheme.Hom.comp_apply, chartL_fst, Scheme.Hom.comp_apply]
  have h : (chartZ W₀).base ((Spec.map (CommRingCat.ofHom
      ((coordinateRingTensorEquiv' W₀ (AlgebraicClosure K)).toRingHom.comp
        Algebra.TensorProduct.includeLeftRingHom))).base x) ∈ (chartZ W₀).opensRange := ⟨_, rfl⟩
  rwa [opensRange_chartZ] at h

open scoped Classical in
set_option maxHeartbeats 1000000 in
/-- **`ChartDivisorClass` holds.** -/
theorem chartDivisorClass : ChartDivisorClass W₀ := by
  refine ⟨rho0 W₀, fun s hs => ?_⟩
  set g := fvpOf s hs
  have hgpt : fvpPt W₀ (AlgebraicClosure K) g =
      (pullback.fst (projectionOf W₀) (Stacks.Frobenius.specAlgebraMap K (AlgebraicClosure K))).base
        (secPt s hs).1 := by
    rw [← fvpPt_eq W₀ (AlgebraicClosure K) g (IsLocalRing.closedPoint (AlgebraicClosure K))]
    rfl
  by_cases hz : fvpPt W₀ (AlgebraicClosure K) g ∈ chartOpen W₀
  · -- the section lies in the chart
    set ψ := fvpChartEquiv W₀ (AlgebraicClosure K) ⟨g, hz⟩
    have hψ : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ chartZ W₀ = g.1 :=
      congrArg (fun z => z.1.1) ((fvpChartEquiv W₀ (AlgebraicClosure K)).symm_apply_apply ⟨g, hz⟩)
    set t := Spec.map (CommRingCat.ofHom (extendHom W₀ (AlgebraicClosure K) ψ))
    have hfac : t ≫ jC W₀ = s := by
      rw [specMap_extendHom_chartL]
      apply pullback.hom_ext
      · rw [pullback.lift_fst, hψ]
        rfl
      · rw [pullback.lift_snd]
        exact hs.symm
    set x0 := t.base (IsLocalRing.closedPoint (AlgebraicClosure K))
    have hx0 : x0.asIdeal = WeierstrassCurve.Affine.CoordinateRing.XYIdeal (W₀.baseChange (AlgebraicClosure K)).toAffine
        (RamanujanWeil.ChartPoints.x₀ W₀ _ ψ) (Polynomial.C (RamanujanWeil.ChartPoints.y₀ W₀ _ ψ)) := by
      rw [RamanujanWeil.ChartPoints.specMap_closedPoint_asIdeal, RamanujanWeil.ChartPoints.ker_extendHom]
    have hclosed : IsClosed ({x0} : Set (Spec (.of (RC W₀)))) := by
      refine (PrimeSpectrum.isClosed_singleton_iff_isMaximal x0).2 ?_
      rw [hx0]
      exact ChartDedekind.XYIdeal_isMaximal (RamanujanWeil.ChartPoints.equation_x₀_y₀ W₀ _ ψ)
    set x : closedPoints (Spec (.of (RC W₀))) := ⟨x0, hclosed⟩
    have hmap : closedPointsMapOfOpenImmersion (jC W₀ ≫ Jac.gw W₀) (Jac.gw W₀) (jC W₀) x =
        secPt s hs := by
      apply Subtype.ext
      rw [closedPointsMapOfOpenImmersion_coe]
      have h := congrArg (fun f : Spec (.of (AlgebraicClosure K)) ⟶ Jac.Ew W₀ =>
        f.base (IsLocalRing.closedPoint (AlgebraicClosure K))) hfac
      exact h
    have hns := (WeierstrassCurve.Affine.equation_iff_nonsingular).1
      (RamanujanWeil.ChartPoints.equation_x₀_y₀ W₀ (AlgebraicClosure K) ψ)
    have hpt : fvpEquivPoint W₀ (AlgebraicClosure K) g = WeierstrassCurve.Affine.Point.some _ _ hns := by
      unfold fvpEquivPoint
      rw [Equiv.trans_apply,
        Equiv.sumCompl_symm_apply_of_pos (p := fun g => fvpPt W₀ (AlgebraicClosure K) g ∈ chartOpen W₀) hz]
      rfl
    change specClassMap (not_isField_RC W₀) (closedPointClassGroupRestriction
      (jC W₀ ≫ Jac.gw W₀) (Jac.gw W₀) (jC W₀) (QuotientAddGroup.mk (Finsupp.single (secPt s hs) 1))) = _
    rw [closedPointClassGroupRestriction_mk,
      restriction_single_of_eq W₀ x _ hmap, specClassMap_single, hpt,
      RamanujanWeil.ChartPoints.toClass_some_eq_mk0]
    exact congrArg (fun I : (Ideal (RC W₀))⁰ => Additive.ofMul (ClassGroup.mk0 I)) (Subtype.ext hx0)
  · -- the section is off the chart: it is the origin
    have hoff : ∀ x, closedPointsMapOfOpenImmersion (jC W₀ ≫ Jac.gw W₀) (Jac.gw W₀) (jC W₀) x ≠
        secPt s hs := by
      intro x hx
      apply hz
      rw [hgpt, ← hx, closedPointsMapOfOpenImmersion_coe]
      exact fst_chart_mem W₀ x.1
    have hpt : fvpEquivPoint W₀ (AlgebraicClosure K) g = 0 := by
      unfold fvpEquivPoint
      rw [Equiv.trans_apply,
        Equiv.sumCompl_symm_apply_of_neg (p := fun g => fvpPt W₀ (AlgebraicClosure K) g ∈ chartOpen W₀) hz]
      rfl
    change specClassMap (not_isField_RC W₀) (closedPointClassGroupRestriction
      (jC W₀ ≫ Jac.gw W₀) (Jac.gw W₀) (jC W₀) (QuotientAddGroup.mk (Finsupp.single (secPt s hs) 1))) = _
    rw [closedPointClassGroupRestriction_mk,
      restriction_single_of_not_mem W₀ _ hoff, QuotientAddGroup.mk_zero, map_zero, hpt, map_zero]

/-- **`PicClassBridgeAll` holds**, so Abel–Jacobi and Heisenberg inputs follow. -/
theorem picClassBridgeAll : PicClassBridgeAll K :=
  picClassBridgeAll_of_chartDivisorClass fun W _ => chartDivisorClass W

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge
