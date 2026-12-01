import RamanujanWeil.Arith.TransB2Ext

/-! # Bridge B2 for every `P`, including `P = 0` (translation by the origin is the identity). -/

universe u

open AlgebraicGeometry CategoryTheory WeierstrassCurve WeierstrassCurve.Affine
  CartesianMonoidalCategory MonoidalCategory

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
open scoped Classical CategoryTheory.MonObj

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]

/-- Pulling back along the identity is the identity on function fields. -/
lemma dffm_id (X : Scheme.{u}) [IsIntegral X] (z : X.functionField) :
    dominantFunctionFieldMap (𝟙 X) z = z := by
  obtain ⟨U, hU, s, rfl⟩ := X.presheaf.exists_germ_eq z
  haveI : Nonempty U := ⟨⟨_, hU⟩⟩
  have h := dominantFunctionFieldMap_germToFunctionField_of_mem (𝟙 X) (genericPoint X) U hU U hU
    le_rfl s
  refine h.trans ?_
  have e : Scheme.Hom.appLE (𝟙 X) U U le_rfl = 𝟙 _ := by
    exact (Scheme.Hom.appLE_eq_app (𝟙 X) (U := U)).trans rfl
  rw [e]
  rfl

lemma dffm_congr₀ {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] {a b : X ⟶ Y} [IsDominant a]
    [IsDominant b] (h : a = b) : dominantFunctionFieldMap a = dominantFunctionFieldMap b := by
  subst h; rfl

variable (S : Jac.JacSite W₀)

lemma ajEquiv_zero (hAJ : AbelJacobiMathlib W₀ S) : ajEquiv W₀ S 0 = 1 := by
  have h := ajEquiv_add W₀ S hAJ 0 0
  rw [add_zero] at h
  have h2 : ajEquiv W₀ S 0 * ajEquiv W₀ S 0 = ajEquiv W₀ S 0 * 1 := by
    rw [mul_one]; exact h.symm
  exact mul_left_cancel h2

lemma translate_one_hom {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A] [IsCommMonObj A] :
    (G6.translate (1 : 𝟙_ (Over (Spec (.of k))) ⟶ A)).hom = 𝟙 A := by
  change (toUnit A ≫ 1) * 𝟙 A = 𝟙 A
  rw [MonObj.comp_one, one_mul]

lemma transE_zero (hAJ : AbelJacobiMathlib W₀ S) : transE W₀ S 0 = 𝟙 _ := by
  unfold transE
  rw [ajEquiv_zero W₀ S hAJ, translate_one_hom, Category.id_comp, IsIso.hom_inv_id]

/-- **Bridge B2 for every `P`.** -/
theorem pullback_transE_all (hAJ : AbelJacobiMathlib W₀ S)
    (P : ((Wbar W₀)⁄(AlgebraicClosure K)).Point) (f : Kf (Wbar W₀)) :
    dominantFunctionFieldMap (transE W₀ S P).left (Ψ W₀ f) =
      Ψ W₀ (trans (Wbar W₀) P f) := by
  by_cases hP : P = 0
  · subst hP
    have e : (transE W₀ S 0).left = 𝟙 _ := by rw [transE_zero W₀ S hAJ]; rfl
    rw [dffm_congr₀ e, dffm_id, trans_zero]
    rfl
  · exact pullback_transE W₀ S hAJ P hP f

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

