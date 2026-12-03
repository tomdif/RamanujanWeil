import RamanujanWeil.Ihara.PointsCurve

/-!
# C4 — `K`-points of `projOf W` under a `k`-automorphism of `K`

Precomposing a `K`-point with `Spec σ` is `Point.map σ` on Mathlib points
(`fvpEquivPoint_comp`).
-/

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology WeierstrassCurve
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

universe u

namespace RamanujanWeil.Ihara

noncomputable section

variable {k : Type u} [Field k] (W : WeierstrassCurve k) [W.IsElliptic] (K : Type u) [Field K]
  [Algebra k K]

/-- Precomposition of a `K`-point with `Spec σ`. -/
def fvpComp (σ : K →ₐ[k] K) (g : fieldValuedPoints (projectionOf W) K) :
    fieldValuedPoints (projectionOf W) K :=
  ⟨Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ g.1, by
    rw [Category.assoc, g.2, ← Spec.map_comp]
    congr 1
    ext r
    exact σ.commutes r⟩

theorem fvpPt_fvpComp (σ : K →ₐ[k] K) (g : fieldValuedPoints (projectionOf W) K) :
    fvpPt W K (fvpComp W K σ g) = fvpPt W K g := by
  rw [← fvpPt_eq W K (fvpComp W K σ g) (IsLocalRing.closedPoint K)]
  exact fvpPt_eq W K g _

open scoped Classical in
theorem fvpEquivPoint_of_not_mem (g : fieldValuedPoints (projectionOf W) K)
    (hg : fvpPt W K g ∉ chartOpen W) : fvpEquivPoint W K g = 0 := by
  unfold fvpEquivPoint
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg (p := fun g => fvpPt W K g ∈ chartOpen W) (a := g) hg]
  rfl

open scoped Classical in
theorem fvpEquivPoint_of_mem (g : fieldValuedPoints (projectionOf W) K)
    (hg : fvpPt W K g ∈ chartOpen W) :
    ∃ h, fvpEquivPoint W K g = WeierstrassCurve.Affine.Point.some
      (fvpChartEquiv W K ⟨g, hg⟩ (AdjoinRoot.of _ Polynomial.X))
      (fvpChartEquiv W K ⟨g, hg⟩ (AdjoinRoot.root _)) h := by
  refine ⟨?_, ?_⟩
  · exact (equationEquivNonsingular W K (chartAlgHomEquiv W K (fvpChartEquiv W K ⟨g, hg⟩))).2
  · unfold fvpEquivPoint
    rw [Equiv.trans_apply, Equiv.trans_apply,
      Equiv.sumCompl_symm_apply_of_pos (p := fun g => fvpPt W K g ∈ chartOpen W) (a := g) hg]
    rfl

theorem fvpChartEquiv_comp (σ : K →ₐ[k] K) (g : fieldValuedPoints (projectionOf W) K)
    (hg : fvpPt W K g ∈ chartOpen W) :
    fvpChartEquiv W K ⟨fvpComp W K σ g, (fvpPt_fvpComp W K σ g).symm ▸ hg⟩ =
      σ.comp (fvpChartEquiv W K ⟨g, hg⟩) := by
  rw [Equiv.apply_eq_iff_eq_symm_apply]
  refine Subtype.ext (Subtype.ext ?_)
  have hsg := (fvpChartEquiv W K).symm_apply_apply ⟨g, hg⟩
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ g.1 =
    Spec.map (CommRingCat.ofHom (σ.comp (fvpChartEquiv W K ⟨g, hg⟩)).toRingHom) ≫ chartZ W
  have e1 : (Spec.map (CommRingCat.ofHom (fvpChartEquiv W K ⟨g, hg⟩).toRingHom) ≫ chartZ W) =
      g.1 := congrArg (fun x => x.1.1) hsg
  rw [← e1, ← Category.assoc, ← Spec.map_comp]
  rfl

open scoped Classical in
/-- **`K`-points under `Spec σ` are Mathlib points under `σ`.** -/
theorem fvpEquivPoint_comp (σ : K →ₐ[k] K) (g : fieldValuedPoints (projectionOf W) K) :
    fvpEquivPoint W K (fvpComp W K σ g) =
      WeierstrassCurve.Affine.Point.map (W' := W) σ (fvpEquivPoint W K g) := by
  by_cases hg : fvpPt W K g ∈ chartOpen W
  · have hg' : fvpPt W K (fvpComp W K σ g) ∈ chartOpen W := (fvpPt_fvpComp W K σ g).symm ▸ hg
    obtain ⟨h1, e1⟩ := fvpEquivPoint_of_mem W K g hg
    obtain ⟨h2, e2⟩ := fvpEquivPoint_of_mem W K _ hg'
    rw [e1, e2, WeierstrassCurve.Affine.Point.map_some]
    have := fvpChartEquiv_comp W K σ g hg
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    constructor
    · rw [this]; rfl
    · rw [this]; rfl
  · have hg' : fvpPt W K (fvpComp W K σ g) ∉ chartOpen W := (fvpPt_fvpComp W K σ g).symm ▸ hg
    rw [fvpEquivPoint_of_not_mem W K g hg, fvpEquivPoint_of_not_mem W K _ hg', map_zero]

end

end RamanujanWeil.Ihara

