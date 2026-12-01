import RamanujanWeil.Arith.B8Iso
import RamanujanWeil.Arith.B4Ew
import RamanujanWeil.Arith.ChartDivisorClassProof

/-!
# The Jacobian `J_W` as a curve, and translations on it (bridge B8, part 2)

Through the Abel–Jacobi isomorphism `aj : E_W ≅ J_W`:
* `J_W → Spec k̄` is a smooth proper curve (`isCurve_J`, ...), as `(aj⁻¹) ≫ (E_W → Spec k̄)`;
* the translation of `J_W` by `aj(P)` is intertwined with `transE P` by `ι = aj⁻¹`
  (`tJ_comp_ι`).
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory WeierstrassCurve WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 Stacks.Zeta
  RamanujanWeil.Arith.Deuring.Geom.G6
open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]
  (S : Jac.JacSite W₀)

/-- `ι = aj⁻¹ : J_W ⟶ E_W`. -/
abbrev ιJ : S.J.left ⟶ Jac.Ew W₀ := (inv S.aj).left

instance : IsIso (ιJ W₀ S) := (inferInstance : IsIso ((Over.forget _).map (inv S.aj)))

lemma ιJ_comp_gw : ιJ W₀ S ≫ Jac.gw W₀ = S.J.hom := Over.w (inv S.aj)

instance isCurve_J : IsCurve (AlgebraicClosure K) S.J.hom := by
  rw [← ιJ_comp_gw]
  have : Nonempty S.J.left := ⟨(inv (ιJ W₀ S)).base (genericPoint _)⟩
  exact isCurve_comp_openImmersion _ (Jac.gw W₀) (ιJ W₀ S)

instance isProper_J : IsProper S.J.hom := by rw [← ιJ_comp_gw]; infer_instance

instance smooth_J : Smooth S.J.hom := by rw [← ιJ_comp_gw]; infer_instance

instance isIntegral_J : IsIntegral S.J.left :=
  (isCurve_J W₀ S).toIsVariety.toIsIntegral

instance isLocallyNoetherian_J : IsLocallyNoetherian S.J.left :=
  LocallyOfFiniteType.isLocallyNoetherian S.J.hom

/-- Translation of `J_W` by a point. -/
abbrev tJ (x : 𝟙_ (Over (Spec (.of (AlgebraicClosure K)))) ⟶ S.J) : S.J.left ⟶ S.J.left :=
  (G6.translate x).hom.left

/-- **`t_{aj P} ≫ ι = ι ≫ τ_P`.** -/
lemma tJ_comp_ι (P : ((Wbar W₀)⁄(AlgebraicClosure K)).Point) :
    tJ W₀ S (ajEquiv W₀ S P) ≫ ιJ W₀ S =
      ιJ W₀ S ≫ ((transE W₀ S P).left : Jac.Ew W₀ ⟶ Jac.Ew W₀) := by
  change ((G6.translate (ajEquiv W₀ S P)).hom ≫ inv S.aj).left =
    (inv S.aj ≫ transE W₀ S P).left
  congr 1
  unfold transE
  simp only [IsIso.inv_hom_id_assoc]

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge
