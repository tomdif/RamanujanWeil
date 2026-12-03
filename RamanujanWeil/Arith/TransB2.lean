import RamanujanWeil.Arith.TransAssembly

/-! # Bridge B2: geometric translation = algebraic translation on regular functions -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WeierstrassCurve
  WeierstrassCurve.Affine Polynomial Order

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open RamanujanWeil.Ihara RamanujanWeil.ChartBaseChange RamanujanWeil.ChartPoints
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.ValGeo
open RamanujanWeil.ChartOrder
open scoped Classical

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]

set_option maxHeartbeats 400000 in
/-- **Bridge B2 on regular functions**: `τ_P^* ∘ Ψ = Ψ ∘ trans_P` on `k̄[W]`, `P = −(x₀,y₀)`. -/
theorem pullback_transE_alg (S : Jac.JacSite W₀) (hAJ : AbelJacobiMathlib W₀ S)
    {x₀ y₀ : AlgebraicClosure K} (h : ((Wbar W₀)⁄(AlgebraicClosure K)).Nonsingular x₀ y₀)
    (r : Rg (Wbar W₀)) :
    dominantFunctionFieldMap (transE W₀ S (-(Point.some x₀ y₀ h))).left
        (Ψ W₀ (algebraMap _ (Kf (Wbar W₀)) r)) =
      Ψ W₀ (trans (Wbar W₀) (-(Point.some x₀ y₀ h)) (algebraMap _ (Kf (Wbar W₀)) r)) := by
  set P : ((Wbar W₀)⁄(AlgebraicClosure K)).Point := -(Point.some x₀ y₀ h) with hP
  have hτ : ((transE W₀ S P).left : Jac.Ew W₀ ⟶ Jac.Ew W₀) ≫ Jac.gw W₀ = Jac.gw W₀ := Over.w (transE W₀ S P)
  apply (Φ W₀).injective
  rw [Φ_Ψ]
  have hT : Infinite (({x₀}ᶜ : Set (AlgebraicClosure K))) :=
    (Set.finite_singleton x₀).infinite_compl.to_subtype
  refine eq_of_exists_hasValAt (S := Set.range fun t : ({x₀}ᶜ : Set (AlgebraicClosure K)) =>
      yOf W₀ t.1)
    (Set.infinite_range_of_injective fun a b hab => Subtype.ext (yOf_injective W₀ hab))
    (by rintro _ ⟨t, rfl⟩; exact ne_bot_of_XY (yOf_asIdeal W₀ t.1)) ?_
  rintro _ ⟨⟨x₁, hx₁⟩, rfl⟩
  have hx : x₁ ≠ x₀ := hx₁
  set y₁ := (exists_y W₀ x₁).choose
  have hns' : ((Wbar W₀)⁄(AlgebraicClosure K)).Nonsingular x₁ y₁ := (exists_y W₀ x₁).choose_spec
  set Z : ((Wbar W₀)⁄(AlgebraicClosure K)).Point := Point.some x₁ y₁ hns'
  have hZ : Z ≠ 0 := Point.some_ne_zero hns'
  have hZP : Z + P ≠ 0 := fun h0 => hx (Point.some.inj (add_neg_eq_zero.1 h0)).1
  -- right side: the algebraic translation
  have hx' : ptX (Wbar W₀) Z ≠ x₀ := hx
  have hR := hasValAt_of_hasVal hns' (yOf_asIdeal W₀ x₁) hx
    (hasVal_trans h (Z := Z) (hZ := hZ) hx' hZP r)
  rw [Θ_const] at hR
  -- left side: the geometric translation
  set z : Sec W₀ S := (secEquiv W₀ S).symm Z
  have hz : secEquiv W₀ S z = Z := (secEquiv W₀ S).apply_symm_apply Z
  obtain ⟨ya, hya, hyaI⟩ := exists_chartPt W₀ z.left (sec_w W₀ S z) hns' hz
  have hya' : ya = yOf W₀ x₁ := PrimeSpectrum.ext hyaI
  have hz' : secEquiv W₀ S (z ≫ transE W₀ S P) = Z + P := by
    rw [secEquiv_comp_transE W₀ S hAJ, hz]
  obtain ⟨x₂, y₂, hns₂, hZP2⟩ : ∃ (x₂ y₂ : AlgebraicClosure K)
      (hns₂ : ((Wbar W₀)⁄(AlgebraicClosure K)).Nonsingular x₂ y₂),
      Z + P = Point.some x₂ y₂ hns₂ := by
    cases hc : Z + P with
    | zero => exact absurd hc hZP
    | some x₂ y₂ hns₂ => exact ⟨x₂, y₂, hns₂, rfl⟩
  have hL0 := hasValAt_chart W₀ (z ≫ transE W₀ S P).left (sec_w W₀ S _) hns₂
    (hz'.trans hZP2) hns₂ r
  rw [Ψ_const] at hL0
  have hbase : ((z ≫ transE W₀ S P).left : Spec (.of (AlgebraicClosure K)) ⟶ Jac.Ew W₀).base
      (IsLocalRing.closedPoint _) = ((transE W₀ S P).left : Jac.Ew W₀ ⟶ Jac.Ew W₀).base ((jC W₀).base ya) := by
    rw [hya]
    rfl
  have hL1 := HasValAt_pullback' (X := Jac.Ew W₀) (Y := Jac.Ew W₀) ((transE W₀ S P).left : Jac.Ew W₀ ⟶ Jac.Ew W₀) hbase.symm hL0
  rw [dffm_cE W₀ ((transE W₀ S P).left : Jac.Ew W₀ ⟶ Jac.Ew W₀) hτ, hasValAt_chart_iff, Φ_cE] at hL1
  subst hya'
  beta_reduce
  refine ⟨_, hL1, ?_⟩
  have hev : ∀ (Z' : ((Wbar W₀)⁄(AlgebraicClosure K)).Point) (h1 : Z' ≠ 0),
      Z' = Point.some x₂ y₂ hns₂ →
        evPt (Wbar W₀) Z' h1 r = evPt (Wbar W₀) (Point.some x₂ y₂ hns₂) (Point.some_ne_zero hns₂) r := by
    rintro _ _ rfl
    rfl
  rwa [hev _ hZP hZP2] at hR

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

#print axioms RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge.pullback_transE_alg
