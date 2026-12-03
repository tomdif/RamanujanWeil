import RamanujanWeil.Arith.TransGeom
import RamanujanWeil.Arith.ChartDivisorClassProof
import RamanujanWeil.Arith.ChartValues

/-!
# Geometric translations act on functions as the algebraic `trans` (bridge B2, part 4)

Chart points of sections: a `k̄`-point of `E_W` which is the affine point `(x₀, y₀)` is the image
under the chart `Spec k̄[W] → E_W` of the closed point with ideal `(X − x₀, Y − y₀)`
(`exists_chartPt`).
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WeierstrassCurve
  WeierstrassCurve.Affine Polynomial

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open RamanujanWeil.Ihara RamanujanWeil.ChartBaseChange RamanujanWeil.ChartPoints
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]

open scoped Classical in
/-- **The chart point of an affine section.** -/
theorem exists_chartPt (s : Spec (.of (AlgebraicClosure K)) ⟶ Jac.Ew W₀)
    (hs : s ≫ Jac.gw W₀ = 𝟙 _) {x₀ y₀ : AlgebraicClosure K}
    (hns : (W₀.baseChange (AlgebraicClosure K)).toAffine.Nonsingular x₀ y₀)
    (hpt : fvpEquivPoint W₀ (AlgebraicClosure K) (fvpOf s hs) = Point.some _ _ hns) :
    ∃ y : Spec (.of (RC W₀)), (jC W₀).base y = s.base (IsLocalRing.closedPoint _) ∧
      y.asIdeal = CoordinateRing.XYIdeal (W₀.baseChange (AlgebraicClosure K)).toAffine x₀
        (C y₀) := by
  set g := fvpOf s hs
  have hz : fvpPt W₀ (AlgebraicClosure K) g ∈ chartOpen W₀ := by
    by_contra hz
    have h0 : fvpEquivPoint W₀ (AlgebraicClosure K) g = 0 := by
      unfold fvpEquivPoint
      rw [Equiv.trans_apply,
        Equiv.sumCompl_symm_apply_of_neg (p := fun g => fvpPt W₀ (AlgebraicClosure K) g ∈ chartOpen W₀) hz]
      rfl
    rw [hpt] at h0
    exact Point.some_ne_zero hns h0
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
  have hns' := (WeierstrassCurve.Affine.equation_iff_nonsingular).1
    (equation_x₀_y₀ W₀ (AlgebraicClosure K) ψ)
  have hpt' : fvpEquivPoint W₀ (AlgebraicClosure K) g = Point.some _ _ hns' := by
    unfold fvpEquivPoint
    rw [Equiv.trans_apply,
      Equiv.sumCompl_symm_apply_of_pos (p := fun g => fvpPt W₀ (AlgebraicClosure K) g ∈ chartOpen W₀) hz]
    rfl
  rw [hpt'] at hpt
  obtain ⟨hx, hy⟩ := Point.some.inj hpt
  refine ⟨t.base (IsLocalRing.closedPoint (AlgebraicClosure K)), ?_, ?_⟩
  · exact congrArg (fun f : Spec (.of (AlgebraicClosure K)) ⟶ Jac.Ew W₀ =>
      f.base (IsLocalRing.closedPoint (AlgebraicClosure K))) hfac
  · rw [specMap_closedPoint_asIdeal, ker_extendHom, hx, hy]

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge
