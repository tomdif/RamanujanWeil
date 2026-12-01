import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# C3 — an automorphism preserving a closed subscheme restricts to it
-/

universe u

open AlgebraicGeometry CategoryTheory

namespace RamanujanWeil.C3

/-- **Restriction of a stable automorphism.** If `φ⁻¹(Z) = Z` for the closed subscheme `Z` of
the ideal sheaf `I`, then `φ` restricts to an automorphism of `Z`. -/
theorem exists_restrict_iso {B : Scheme.{u}} (I : B.IdealSheafData) (φ : B ⟶ B) [IsIso φ]
    (h : I.comap φ = I) :
    ∃ Ψ : I.subscheme ⟶ I.subscheme, IsIso Ψ ∧ Ψ ≫ I.subschemeι = I.subschemeι ≫ φ := by
  have hle : ∀ (f : B ⟶ B), I.comap f = I → I ≤ I.map f := fun f hf => by
    have := Scheme.IdealSheafData.le_map_comap (f := f) (J := I)
    rwa [hf] at this
  have h' : I.comap (inv φ) = I := by
    conv_lhs => rw [← h]
    rw [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  let Ψ := Scheme.IdealSheafData.subschemeMap I I φ (hle φ h)
  let Ψ' := Scheme.IdealSheafData.subschemeMap I I (inv φ) (hle _ h')
  have hΨ : Ψ ≫ I.subschemeι = I.subschemeι ≫ φ :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  have hΨ' : Ψ' ≫ I.subschemeι = I.subschemeι ≫ inv φ :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  refine ⟨Ψ, ⟨Ψ', ?_, ?_⟩, hΨ⟩
  · rw [← cancel_mono I.subschemeι, Category.assoc, hΨ', reassoc_of% hΨ, IsIso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · rw [← cancel_mono I.subschemeι, Category.assoc, hΨ, reassoc_of% hΨ', IsIso.inv_hom_id,
      Category.comp_id, Category.id_comp]

end RamanujanWeil.C3

