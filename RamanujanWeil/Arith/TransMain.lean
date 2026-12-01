import RamanujanWeil.Arith.TransBridge
import RamanujanWeil.Arith.DeuringG7HeisEval
import RamanujanWeil.Arith.ChartSpecClassGroup

/-!
# Function-field identifications and chart values on `E_W` (bridge B2, part 5)

* `Θ : k̄(W) ≃ k̄(Spec k̄[W])` (both fraction fields of `k̄[W]`), `Φ : k̄(E_W) ≃ k̄(Spec k̄[W])`
  (restriction to the chart), `Ψ = Θ ≫ Φ⁻¹ : k̄(W) ≃ k̄(E_W)`.
* `hasValAt_chart`: at the `k̄`-point of `E_W` which is the affine point `Z`, a regular function
  `r ∈ k̄[W]` has value `r(Z)`.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WeierstrassCurve
  WeierstrassCurve.Affine Polynomial Order

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open RamanujanWeil.Ihara RamanujanWeil.ChartBaseChange RamanujanWeil.ChartPoints
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.ValGeo

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]

/-- The function field of `Spec k̄[W]` as a `k̄[W]`-algebra. -/
noncomputable instance algSpec : Algebra (RC W₀) (Spec (.of (RC W₀))).functionField :=
  AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec (CommRingCat.of (RC W₀))

instance fracSpec : IsFractionRing (RC W₀) (Spec (.of (RC W₀))).functionField :=
  AlgebraicGeometry.functionField_isFractionRing_of_affine (CommRingCat.of (RC W₀))

lemma algebraMap_spec_eq (r : RC W₀) :
    algebraMap (RC W₀) (Spec (.of (RC W₀))).functionField r = RamanujanWeil.ChartOrder.gl r :=
  rfl

noncomputable instance algSpec' : Algebra (Rg (Wbar W₀)) (Spec (.of (RC W₀))).functionField :=
  algSpec W₀

instance fracSpec' : IsFractionRing (Rg (Wbar W₀)) (Spec (.of (RC W₀))).functionField :=
  fracSpec W₀

/-- `Θ : k̄(W) ≃ k̄(Spec k̄[W])`. -/
def Θ : Kf (Wbar W₀) ≃+* (Spec (.of (RC W₀))).functionField :=
  (IsLocalization.algEquiv (nonZeroDivisors (Rg (Wbar W₀))) (Kf (Wbar W₀))
    (Spec (.of (RC W₀))).functionField).toRingEquiv

lemma Θ_algebraMap (r : Rg (Wbar W₀)) :
    Θ W₀ (algebraMap (Rg (Wbar W₀)) (Kf (Wbar W₀)) r) = RamanujanWeil.ChartOrder.gl (R := RC W₀) r :=
  (IsLocalization.algEquiv (nonZeroDivisors (Rg (Wbar W₀))) (Kf (Wbar W₀))
    (Spec (.of (RC W₀))).functionField).commutes r

instance : IsDominant (jC W₀) :=
  ⟨((jC W₀).isOpenEmbedding.isOpen_range).dense (Set.range_nonempty _)⟩

/-- `Φ : k̄(E_W) ≃ k̄(Spec k̄[W])`, restriction to the chart. -/
def Φ : (Jac.Ew W₀).functionField ≃+* (Spec (.of (RC W₀))).functionField :=
  Stacks.Chow.functionFieldEquiv_openImmersion (jC W₀)

/-- `Ψ : k̄(W) ≃ k̄(E_W)`. -/
def Ψ : Kf (Wbar W₀) ≃+* (Jac.Ew W₀).functionField := (Θ W₀).trans (Φ W₀).symm

lemma Φ_Ψ (f : Kf (Wbar W₀)) : Φ W₀ (Ψ W₀ f) = Θ W₀ f := by
  simp [Ψ]

/-- **Values move across the chart.** -/
lemma hasValAt_chart_iff (y : Spec (.of (RC W₀))) (f c : (Jac.Ew W₀).functionField) :
    HasValAt ((jC W₀).base y) f c ↔ HasValAt y (Φ W₀ f) (Φ W₀ c) := by
  have hord : ∀ g, (Spec (.of (RC W₀))).ord (Φ W₀ g) y = (Jac.Ew W₀).ord g ((jC W₀).base y) :=
    fun g => Stacks.Chow.ord_dominantFunctionFieldMap_of_isOpenImmersion (jC W₀) g y
  unfold HasValAt
  rw [← map_sub, hord, (Φ W₀).injective.eq_iff]

open scoped Classical in
/-- The kernel of evaluation at an affine point is `⟨X − x₁, Y − y₁⟩`. -/
lemma ker_evPt {x₁ y₁ : AlgebraicClosure K}
    (hns : ((Wbar W₀)⁄(AlgebraicClosure K)).Nonsingular x₁ y₁) :
    RingHom.ker (evPt (Wbar W₀) (Point.some _ _ hns) (Point.some_ne_zero hns)) =
      CoordinateRing.XYIdeal ((Wbar W₀)⁄(AlgebraicClosure K)) x₁ (C y₁) := by
  have hle : CoordinateRing.XYIdeal ((Wbar W₀)⁄(AlgebraicClosure K)) x₁ (C y₁) ≤
      RingHom.ker (evPt (Wbar W₀) (Point.some _ _ hns) (Point.some_ne_zero hns)) := by
    refine Ideal.span_le.2 ?_
    rintro z (rfl | rfl)
    · refine (RingHom.mem_ker).2 ?_
      rw [RamanujanWeil.ChartDedekind.XClass_eq, map_sub, AlgHom.commutes]
      erw [evPt_xR (Wbar W₀) (Point.some _ _ hns) (Point.some_ne_zero hns)]
      exact sub_self _
    · refine (RingHom.mem_ker).2 ?_
      rw [RamanujanWeil.ChartDedekind.YClass_eq, map_sub, AlgHom.commutes]
      erw [evPt_yR (Wbar W₀) (Point.some _ _ hns) (Point.some_ne_zero hns)]
      exact sub_self _
  exact ((RamanujanWeil.ChartDedekind.XYIdeal_isMaximal hns.1).eq_of_le
    (RingHom.ker_ne_top _) hle).symm

open scoped Classical in
/-- **Values of regular functions at chart points.** -/
theorem hasValAt_chart (s : Spec (.of (AlgebraicClosure K)) ⟶ Jac.Ew W₀)
    (hs : s ≫ Jac.gw W₀ = 𝟙 _) {x₁ y₁ : AlgebraicClosure K}
    (hns : (W₀.baseChange (AlgebraicClosure K)).toAffine.Nonsingular x₁ y₁)
    (hpt : fvpEquivPoint W₀ (AlgebraicClosure K) (fvpOf s hs) = Point.some _ _ hns)
    (hns' : ((Wbar W₀)⁄(AlgebraicClosure K)).Nonsingular x₁ y₁)
    (r : Rg (Wbar W₀)) :
    HasValAt (s.base (IsLocalRing.closedPoint _)) (Ψ W₀ (algebraMap _ (Kf (Wbar W₀)) r))
      (Ψ W₀ (algebraMap (AlgebraicClosure K) (Kf (Wbar W₀))
        (evPt (Wbar W₀) (Point.some _ _ hns') (Point.some_ne_zero hns') r))) := by
  obtain ⟨y, hy, hyI⟩ := exists_chartPt W₀ s hs hns hpt
  rw [← hy, hasValAt_chart_iff, Φ_Ψ, Φ_Ψ, ← ιK_algebraMap (Wbar W₀), Θ_algebraMap,
    Θ_algebraMap]
  have hyI' : y.asIdeal = CoordinateRing.XYIdeal ((Wbar W₀)⁄(AlgebraicClosure K)) x₁ (C y₁) :=
    hyI
  have hne : y.asIdeal ≠ ⊥ := by
    intro h0
    have hx : CoordinateRing.XClass ((Wbar W₀)⁄(AlgebraicClosure K)) x₁ ∈ y.asIdeal := by
      rw [hyI']
      exact Ideal.subset_span (Set.mem_insert _ _)
    rw [h0] at hx
    exact CoordinateRing.XClass_ne_zero x₁ hx
  refine RamanujanWeil.ChartOrder.hasValAt_of_sub_mem y hne
    (RamanujanWeil.ChartClassGroup.coheight_eq_one y hne) _ _ ?_
  rw [hyI', ← ker_evPt W₀ hns']
  have key : evPt (Wbar W₀) (Point.some _ _ hns') (Point.some_ne_zero hns')
      (r - algebraMap (AlgebraicClosure K) (Rg (Wbar W₀))
        (evPt (Wbar W₀) (Point.some _ _ hns') (Point.some_ne_zero hns') r)) = 0 := by
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  exact (RingHom.mem_ker).2 key

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge
