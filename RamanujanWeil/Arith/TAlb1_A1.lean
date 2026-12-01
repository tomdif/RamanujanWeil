import RamanujanWeil.Arith.C3FrobStable

/-!
# TAlb1 / A1 — an untranslated theta section

A theta curve `ι : X ↪ B` is `X ≅ Z(t) ↪ B` followed by a translation `t_b`
(`IsThetaCurve`). Pulling `L` back along `t_b⁻¹ = t_{b⁻¹}` gives `L₀ = t_{b⁻¹}^* L` with
section `s₀ = t_{b⁻¹}^* t`, and `Z(s₀) = t_{b⁻¹}⁻¹(Z(t)) = t_b(Z(t))` (Stacks 0B6Y). So `ι`
is the inclusion of the zero scheme of a section of an invertible module, with no translation
(`ThetaCurveGeom.exists_zeroScheme_eq`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

open RamanujanWeil.Arith.Deuring.Geom

/-- **Transport of a closed subscheme along an automorphism.** If `τ ≫ φ = 𝟙` and `φ ≫ τ = 𝟙`,
then `τ` induces an isomorphism `Z ≅ φ⁻¹(Z)` of closed subschemes over `τ`. -/
theorem exists_subscheme_iso_comap {Y : Scheme.{u}} (Z : Y.IdealSheafData) (τ φ : Y ⟶ Y)
    (h₁ : τ ≫ φ = 𝟙 Y) (h₂ : φ ≫ τ = 𝟙 Y) :
    ∃ e : Z.subscheme ≅ (Z.comap φ).subscheme,
      e.hom ≫ (Z.comap φ).subschemeι = Z.subschemeι ≫ τ := by
  have H₁ : Z.comap φ ≤ Z.map τ := by
    have := Scheme.IdealSheafData.le_map_comap (f := τ) (J := Z.comap φ)
    rwa [← Scheme.IdealSheafData.comap_comp, h₁, Scheme.IdealSheafData.comap_id] at this
  have H₂ : Z ≤ (Z.comap φ).map φ := Scheme.IdealSheafData.le_map_comap (f := φ) (J := Z)
  let f₁ := Scheme.IdealSheafData.subschemeMap Z (Z.comap φ) τ H₁
  let f₂ := Scheme.IdealSheafData.subschemeMap (Z.comap φ) Z φ H₂
  have hf₁ : f₁ ≫ (Z.comap φ).subschemeι = Z.subschemeι ≫ τ :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  have hf₂ : f₂ ≫ Z.subschemeι = (Z.comap φ).subschemeι ≫ φ :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  refine ⟨⟨f₁, f₂, ?_, ?_⟩, hf₁⟩
  · rw [← cancel_mono Z.subschemeι, Category.assoc, hf₂, reassoc_of% hf₁, h₁,
      Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (Z.comap φ).subschemeι, Category.assoc, hf₁, reassoc_of% hf₂, h₂,
      Category.comp_id, Category.id_comp]

variable {K : Type u} [Field K] [Fintype K]

theorem transl_comp_transl_inv {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B]
    [IsCommMonObj B] (b : Pt B) : (transl b).left ≫ (transl b⁻¹).left = 𝟙 _ := by
  rw [transl_eq_translate, transl_eq_translate, ← Over.comp_left, ← G6.translate_mul_hom,
    mul_inv_cancel, translate_one_hom', Over.id_left]

theorem transl_inv_comp_transl {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B]
    [IsCommMonObj B] (b : Pt B) : (transl b⁻¹).left ≫ (transl b).left = 𝟙 _ := by
  rw [transl_eq_translate, transl_eq_translate, ← Over.comp_left, ← G6.translate_mul_hom,
    inv_mul_cancel, translate_one_hom', Over.id_left]

/-- **A1 (`thetaNormalize`): a theta curve is the zero scheme of a section, untranslated.**
For a theta curve `ι : X ↪ B` there are an invertible `L₀` (namely `t_{b⁻¹}^* L`), a section
`s₀ ≠ 0` (namely `t_{b⁻¹}^* t`) and an isomorphism `X ≅ Z(s₀)` with `ι = X ≅ Z(s₀) ↪ B`. -/
theorem ThetaCurveGeom.exists_zeroScheme_eq {B : Over (Spec (.of (AlgebraicClosure K)))}
    [GrpObj B] [IsCommMonObj B] (T : ThetaCurveGeom B) :
    letI : B.left.Over (Spec (.of (AlgebraicClosure K))) := ⟨B.hom⟩
    ∃ (L₀ : B.left.Modules) (_ : Stacks.Ample.IsInvertibleModule B.left L₀) (s₀ : Γ(L₀, ⊤))
      (_ : s₀ ≠ 0) (j : T.X ≅ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subscheme),
      T.incl = j.hom ≫ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subschemeι := by
  letI : B.left.Over (Spec (.of (AlgebraicClosure K))) := ⟨B.hom⟩
  obtain ⟨L, hLinv, -, -, t, ht0, b, j, hincl⟩ := T.isTheta
  haveI := hLinv
  haveI : AlgebraicGeometry.SheafOfModules.IsInvertible B.left.sheaf.obj
      B.left.ringCatSheaf.property L := hLinv
  set τ := (transl b).left with hτ
  set φ := (transl b⁻¹).left with hφ
  have h₁ : τ ≫ φ = 𝟙 _ := transl_comp_transl_inv b
  have h₂ : φ ≫ τ = 𝟙 _ := transl_inv_comp_transl b
  have hZ : Stacks.RegularSectionSequence.zeroScheme B.left ((Scheme.Modules.pullback φ).obj L)
      (pullbackGlobalSections φ L t) =
      (Stacks.RegularSectionSequence.zeroScheme B.left L t).comap φ := Stacks.Divisors.zeroScheme_pullback φ L t
  obtain ⟨e, he⟩ := exists_subscheme_iso_comap (Stacks.RegularSectionSequence.zeroScheme B.left L t) τ φ h₁ h₂
  refine ⟨(Scheme.Modules.pullback φ).obj L, inferInstance,
    pullbackGlobalSections φ L t, ?_, ?_⟩
  · intro h0
    exact ht0 (RamanujanWeil.C3.pgs_injective φ τ h₁ L (h0.trans (map_zero _).symm))
  · rw [hZ]
    exact ⟨j ≪≫ e, by rw [hincl, Iso.trans_hom, Category.assoc, he]⟩

end RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

