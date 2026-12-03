import RamanujanWeil.Arith.TransMain

/-!
# The only point of `E_W` off the affine chart is the origin (bridge B3, part 1)

`eq_zero_of_not_mem_range`: a point of `E_W = projOf W ×_K k̄` outside the image of the chart
`Spec k̄[W] ⟶ E_W` is the origin `O`. Its first projection lies off `D₊(z)`, hence is the
`K`-rational point `(0 : 1 : 0)`, and the fibre of `E_W` over it is `Spec k̄`, a single point.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open RamanujanWeil.Ihara RamanujanWeil.ChartBaseChange
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]

set_option linter.unusedSectionVars false

lemma subsingleton_spec_field (L : Type u) [Field L] : Subsingleton (Spec (.of L)) :=
  ⟨fun a b => by
    have := a.2
    have := b.2
    exact PrimeSpectrum.ext ((Ideal.eq_bot_of_prime a.asIdeal).trans
      (Ideal.eq_bot_of_prime b.asIdeal).symm)⟩

/-- Points over the origin of `projOf W` are all equal. -/
lemma eq_of_fst_mem_range_zeroOf {a b : Jac.Ew W₀}
    (ha : (pullback.fst (projectionOf W₀) (Stacks.Frobenius.specAlgebraMap K
      (AlgebraicClosure K))).base a ∈ Set.range (zeroOf W₀).base)
    (hb : (pullback.fst (projectionOf W₀) (Stacks.Frobenius.specAlgebraMap K
      (AlgebraicClosure K))).base b ∈ Set.range (zeroOf W₀).base) : a = b := by
  set f := projectionOf W₀
  set g := Stacks.Frobenius.specAlgebraMap K (AlgebraicClosure K)
  have hr := Scheme.Pullback.range_snd (zeroOf W₀) (pullback.fst f g)
  obtain ⟨p, rfl⟩ : a ∈ Set.range (pullback.snd (zeroOf W₀) (pullback.fst f g)).base := by
    rw [hr]; exact ha
  obtain ⟨q, rfl⟩ : b ∈ Set.range (pullback.snd (zeroOf W₀) (pullback.fst f g)).base := by
    rw [hr]; exact hb
  have : IsIso (zeroOf W₀ ≫ f) := by
    rw [show zeroOf W₀ ≫ f = 𝟙 _ from zeroOf_projectionOf W₀]
    infer_instance
  set φ := (pullbackRightPullbackFstIso f g (zeroOf W₀)).hom ≫ pullback.snd (zeroOf W₀ ≫ f) g
  have hφ : Function.Injective φ.base := by
    have : IsIso φ := by unfold φ; infer_instance
    intro x y hxy
    have := congrArg (inv φ).base hxy
    rwa [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, IsIso.hom_inv_id] at this
  have : Subsingleton (Spec (.of (AlgebraicClosure K))) := subsingleton_spec_field _
  rw [hφ (Subsingleton.elim (φ.base p) (φ.base q))]

/-- **Off the chart means the origin.** -/
theorem eq_zero_of_not_mem_range (y : Jac.Ew W₀) (hy : y ∉ Set.range (jC W₀).base) :
    y = (Jac.zeroPt W₀).base (IsLocalRing.closedPoint (AlgebraicClosure K)) := by
  set f := projectionOf W₀
  set g := Stacks.Frobenius.specAlgebraMap K (AlgebraicClosure K)
  have hfst : (pullback.fst f g).base y ∉ chartOpen W₀ := by
    intro hmem
    apply hy
    have hr := Scheme.Pullback.range_map
      (Spec.map (CommRingCat.ofHom (algebraMap K W₀.toAffine.CoordinateRing)))
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) f g
      (chartZ W₀) (𝟙 _) (𝟙 _) (by rw [Category.comp_id, chartZ_projectionOf])
      (by rw [Category.comp_id, Category.id_comp])
    have hy1 : y ∈ Set.range (chartPullback W₀ (AlgebraicClosure K)).base := by
      unfold chartPullback
      rw [hr]
      refine ⟨?_, ⟨(pullback.snd f g).base y, rfl⟩⟩
      have : (pullback.fst f g).base y ∈ (chartZ W₀).opensRange := by
        rw [opensRange_chartZ]; exact hmem
      exact this
    obtain ⟨p, rfl⟩ := hy1
    set h := Spec.map (coordinateRingTensorEquiv' W₀ (AlgebraicClosure K)).toCommRingCatIso.hom ≫
      (pullbackSpecIso K W₀.toAffine.CoordinateRing (AlgebraicClosure K)).inv
    refine ⟨(inv h).base p, ?_⟩
    change (h ≫ chartPullback W₀ (AlgebraicClosure K)).base ((inv h).base p) = _
    rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply (inv h) h, IsIso.inv_hom_id]
    rfl
  have hz : (pullback.fst f g).base y = Ihara.zeroPt W₀ := eq_zeroPt_of_not_mem W₀ _ hfst
  apply eq_of_fst_mem_range_zeroOf
  · rw [hz]
    exact ⟨default, rfl⟩
  · refine ⟨g.base (IsLocalRing.closedPoint _), ?_⟩
    have e : Jac.zeroPt W₀ ≫ pullback.fst f g = g ≫ zeroOf W₀ := pullback.lift_fst _ _ _
    exact (congrArg (fun φ : Spec (.of (AlgebraicClosure K)) ⟶ projOf W₀ =>
      φ.base (IsLocalRing.closedPoint (AlgebraicClosure K))) e).symm

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge
