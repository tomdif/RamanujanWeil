import RamanujanWeil.Arith.C4FrobPt
import RamanujanWeil.Arith.DeuringG7DGeomFamily
import RamanujanWeil.Arith.DeuringDescent

/-!
# C4 — Abel–Jacobi intertwines coordinate Frobenius with `π_W`

`curvePtFvp (z ≫ φ_W) = fvpComp frob (curvePtFvp z)` (`curvePtFvp_geomFrob`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  MonoidalCategory
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

open RamanujanWeil.Ihara RamanujanWeil.Arith.Deuring.Descent RamanujanWeil.Arith.Deuring.Geom
  Stacks.PicardFunctor RamanujanWeil.Arith.Deuring.Geom.Coord Stacks.Groupoids RamanujanWeil.Arith.Deuring.Geom.G7

attribute [local instance] RamanujanWeil.Ihara.fact_ringChar_prime

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]
  (S : Jac.JacSite W₀)

/-- **The geometric Frobenius on `K̄`-points is the coordinate Frobenius.** -/
theorem curvePtFvp_geomFrob (z : 𝟙_ (Over (Spec (.of (AlgebraicClosure K)))) ⟶
    curveOver S.B S.hX S.hk S.f) :
    curvePtFvp W₀ S (z ≫ S.geomFrobO) =
      fvpComp W₀ (AlgebraicClosure K) (frobAlg K).toAlgHom (curvePtFvp W₀ S z) := by
  apply Subtype.ext
  change (z.left ≫ Jac.geomFrob W₀) ≫ pullback.fst _ _ =
    Spec.map (CommRingCat.ofHom (frobAlg K).toAlgHom.toRingHom) ≫ z.left ≫ pullback.fst _ _
  haveI := Jac.charP_k (k := K)
  rw [Category.assoc, geometricFrobeniusBaseChangePow_fst, Nat.mul_one]
  have hσ : Spec.map (CommRingCat.ofHom (frobAlg K).toAlgHom.toRingHom) = Fq K := specMap_σq
  rw [hσ, ← Category.assoc, ← Category.assoc]
  exact (absoluteFrobeniusPow_naturality _ _ _ _ _).symm

theorem curvePtFvp_surjective : Function.Surjective (curvePtFvp W₀ S) := by
  intro g
  have hg : g.1 ≫ (Jac.Yw W₀).hom = 𝟙 _ ≫ Stacks.Frobenius.specAlgebraMap K (AlgebraicClosure K) :=
    g.2.trans (Category.id_comp _).symm
  have hw : pullback.lift g.1 (𝟙 _) hg ≫ Jac.gw W₀ = 𝟙 _ := pullback.lift_snd _ _ _
  refine ⟨Over.homMk (pullback.lift g.1 (𝟙 _) hg) (by
    change pullback.lift g.1 (𝟙 _) hg ≫ S.B.inclusion.map S.f = 𝟙 _
    rw [S.inclusion_map_f]; exact hw), ?_⟩
  apply Subtype.ext
  exact pullback.lift_fst _ _ _

/-- **`e ∘ σ = π ∘ e`** for an Abel–Jacobi identification `e`. -/
theorem aj_frob (e : ((Wbar W₀)⁄(AlgebraicClosure K)).Point ≃+ Additive (Pt S.J))
    (he : ∀ z, e (fvpEquivPoint W₀ (AlgebraicClosure K) (curvePtFvp W₀ S z)) =
      Additive.ofMul (z ≫ S.aj))
    (P : ((Wbar W₀)⁄(AlgebraicClosure K)).Point) :
    e (WeierstrassCurve.Affine.Point.map (W' := W₀) (frobAlg K).toAlgHom P) =
      Additive.ofMul (Additive.toMul (e P) ≫ S.π) := by
  obtain ⟨g, rfl⟩ := (fvpEquivPoint W₀ (AlgebraicClosure K)).surjective P
  obtain ⟨z, rfl⟩ := curvePtFvp_surjective W₀ S g
  rw [← fvpEquivPoint_comp, ← curvePtFvp_geomFrob, he, he, toMul_ofMul, Category.assoc,
    Category.assoc, S.aj_comp_π]

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

