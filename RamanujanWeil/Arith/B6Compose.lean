import RamanujanWeil.Arith.B6RestrictPullback

/-!
# Composing theta isomorphisms in pullback form (bridge B6, part 3)

For open immersions (e.g. automorphisms) `τ₁ τ₂` of `X`, a module `L`, and isomorphisms
`Φᵢ : L|_{τᵢ} ≅ L`, write `ψᵢ = ρᵢ⁻¹ ≫ Φᵢ : τᵢ^* L ≅ L` with `ρ = restrictFunctorIsoPullback`.
Then the composite `(τ₁ ≫ τ₂)^* L ≅ τ₁^* τ₂^* L ≅ τ₁^* L ≅ L` is `ρ₁₂⁻¹` followed by the
restriction-side composite `restrictFunctorComp ≫ (Φ₂)|_{τ₁} ≫ Φ₁` (`pullback_compose_eq`).
-/

universe u

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (τ₁ τ₂ : X ⟶ X) [IsOpenImmersion τ₁] [IsOpenImmersion τ₂]
  (L : X.Modules) (Φ₁ : L.restrict τ₁ ⟶ L) (Φ₂ : L.restrict τ₂ ⟶ L)

/-- `ψ = ρ⁻¹ ≫ Φ : τ^* L ⟶ L`. -/
abbrev pullbackForm (τ : X ⟶ X) [IsOpenImmersion τ] (Φ : L.restrict τ ⟶ L) :
    (pullback τ).obj L ⟶ L :=
  (restrictFunctorIsoPullback τ).inv.app L ≫ Φ

/-- The restriction-side composite `L|_{τ₁ ≫ τ₂} ⟶ L`. -/
abbrev restrictCompose : L.restrict (τ₁ ≫ τ₂) ⟶ L :=
  (restrictFunctorComp τ₁ τ₂).hom.app L ≫ (restrictFunctor τ₁).map Φ₂ ≫ Φ₁

/-- **Composition in pullback form.** -/
theorem pullback_compose_eq :
    (pullbackComp τ₁ τ₂).inv.app L ≫ (pullback τ₁).map (pullbackForm L τ₂ Φ₂) ≫
        pullbackForm L τ₁ Φ₁ =
      pullbackForm L (τ₁ ≫ τ₂) (restrictCompose τ₁ τ₂ L Φ₁ Φ₂) := by
  have K := congrArg (fun φ => φ.app L) (restrictFunctorIsoPullback_comp' τ₁ τ₂)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at K
  rw [← cancel_epi ((restrictFunctorIsoPullback (τ₁ ≫ τ₂)).hom.app L)]
  simp only [pullbackForm, restrictCompose, Iso.hom_inv_id_app_assoc]
  rw [K]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Functor.map_comp]
  have n := (restrictFunctorIsoPullback τ₁).hom.naturality ((restrictFunctorIsoPullback τ₂).inv.app L ≫ Φ₂)
  simp only [Functor.map_comp] at n
  have n' : (restrictFunctorIsoPullback τ₁).hom.app ((pullback τ₂).obj L) ≫
      (pullback τ₁).map ((restrictFunctorIsoPullback τ₂).inv.app L) ≫ (pullback τ₁).map Φ₂ =
      (restrictFunctor τ₁).map ((restrictFunctorIsoPullback τ₂).inv.app L) ≫
        (restrictFunctor τ₁).map Φ₂ ≫ (restrictFunctorIsoPullback τ₁).hom.app L := by
    simpa only [Category.assoc] using n.symm
  rw [reassoc_of% n', ← Functor.map_comp_assoc (restrictFunctor τ₁)
    ((restrictFunctorIsoPullback τ₂).hom.app L), Iso.hom_inv_id_app]
  simp

end AlgebraicGeometry.Scheme.Modules
