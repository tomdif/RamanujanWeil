import RamanujanWeil.Arith.B6Stalk

/-!
# Generic-stalk multiplier of a composite of theta isomorphisms (bridge B6, part 5)

`restrictFunctorComp` is compatible with the identifications of generic stalks (`E_comp`).
Consequently, if `Φᵢ : L|_{τᵢ} ⟶ L` multiplies the generic value by `fᵢ`, the restriction-side
composite multiplies it by `τ₁^♯ f₂ · f₁` (`stalk_restrictCompose`).
-/

universe u

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

namespace RamanujanWeil.B6

open Stacks.AlgebraicGeometry.ReflexiveModules

variable {X : Scheme.{u}} [IsIntegral X] (τ₁ τ₂ : X ⟶ X) [IsOpenImmersion τ₁]
  [IsOpenImmersion τ₂] [IsDominant τ₁] [IsDominant τ₂] [IsDominant (τ₁ ≫ τ₂)]

/-- **`restrictFunctorComp` on generic stalks.** -/
lemma E_comp (L : X.Modules) (m : (L.restrict (τ₁ ≫ τ₂)).presheaf.stalk (genericPoint X)) :
    genericStalkRestrictAddEquiv τ₂ L (genericStalkRestrictAddEquiv τ₁ (L.restrict τ₂)
        (stalkMapOfHom ((Scheme.Modules.restrictFunctorComp τ₁ τ₂).hom.app L) (genericPoint X) m)) =
      genericStalkRestrictAddEquiv (τ₁ ≫ τ₂) L m := by
  obtain ⟨V, hV, t, rfl⟩ := (L.restrict (τ₁ ≫ τ₂)).presheaf.exists_germ_eq m
  have hVV : (τ₁ ≫ τ₂) ''ᵁ V = τ₂ ''ᵁ (τ₁ ''ᵁ V) := by simp
  set t'' : Γ(L, τ₂ ''ᵁ (τ₁ ''ᵁ V)) := L.presheaf.map (eqToHom hVV.symm).op t
  have hV1 : genericPoint X ∈ τ₁ ''ᵁ V := by
    rw [← genericPoint_eq_of_isOpenImmersion τ₁]; exact ⟨_, hV, rfl⟩
  have h0 : stalkMapOfHom ((Scheme.Modules.restrictFunctorComp τ₁ τ₂).hom.app L) (genericPoint X)
      ((L.restrict (τ₁ ≫ τ₂)).presheaf.germ V (genericPoint X) hV t) =
      ((L.restrict τ₂).restrict τ₁).presheaf.germ V (genericPoint X) hV t'' :=
    stalkMapOfHom_germ _ _ _ _ _
  have h1 : genericStalkRestrictAddEquiv τ₁ (L.restrict τ₂)
      (((L.restrict τ₂).restrict τ₁).presheaf.germ V (genericPoint X) hV t'') =
      (L.restrict τ₂).presheaf.germ (τ₁ ''ᵁ V) (genericPoint X) hV1 t'' := E_germ τ₁ (L.restrict τ₂) V hV t''
  have h2 := E_germ τ₂ L (τ₁ ''ᵁ V) hV1 t''
  have h3 := E_germ (τ₁ ≫ τ₂) L V hV t
  rw [h0, h1, h2, h3]
  exact ConcreteCategory.congr_hom (L.presheaf.germ_res (eqToHom hVV.symm) (genericPoint X) _)
    (show Γ(L, (τ₁ ≫ τ₂) ''ᵁ V) from t)

/-- **Multiplier of a composite.** If `Φᵢ` sends `v` (read on `L|_{τᵢ}`) to `fᵢ • v`, the
restriction-side composite sends `v` (read on `L|_{τ₁ ≫ τ₂}`) to `(τ₁^♯ f₂ · f₁) • v`. -/
theorem stalk_restrictCompose (L : X.Modules) (Φ₁ : L.restrict τ₁ ⟶ L) (Φ₂ : L.restrict τ₂ ⟶ L)
    (v : L.presheaf.stalk (genericPoint X)) (f₁ f₂ : X.functionField)
    (h₁ : stalkMapOfHom Φ₁ (genericPoint X) ((genericStalkRestrictAddEquiv τ₁ L).symm v) = f₁ • v)
    (h₂ : stalkMapOfHom Φ₂ (genericPoint X) ((genericStalkRestrictAddEquiv τ₂ L).symm v) = f₂ • v) :
    stalkMapOfHom (Scheme.Modules.restrictCompose τ₁ τ₂ L Φ₁ Φ₂) (genericPoint X)
        ((genericStalkRestrictAddEquiv (τ₁ ≫ τ₂) L).symm v) =
      (Stacks.Chow.functionFieldEquiv_openImmersion τ₁ f₂ * f₁) • v := by
  set w := (genericStalkRestrictAddEquiv (τ₁ ≫ τ₂) L).symm v
  set m' := stalkMapOfHom ((Scheme.Modules.restrictFunctorComp τ₁ τ₂).hom.app L) (genericPoint X) w
  have hm' : genericStalkRestrictAddEquiv τ₁ (L.restrict τ₂) m' =
      (genericStalkRestrictAddEquiv τ₂ L).symm v := by
    apply (genericStalkRestrictAddEquiv τ₂ L).injective
    rw [E_comp, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  set m'' := stalkMapOfHom ((Scheme.Modules.restrictFunctor τ₁).map Φ₂) (genericPoint X) m'
  have hm'' : m'' = Stacks.Chow.functionFieldEquiv_openImmersion τ₁ f₂ •
      (genericStalkRestrictAddEquiv τ₁ L).symm v := by
    apply (genericStalkRestrictAddEquiv τ₁ L).injective
    rw [E_natural, hm', h₂, genericStalkRestrictAddEquiv_smul, AddEquiv.apply_symm_apply]
  simp only [Scheme.Modules.restrictCompose, stalkMapOfHom_comp_apply]
  change stalkMapOfHom Φ₁ (genericPoint X) m'' = _
  rw [hm'', Stacks.AlgebraicGeometry.ReflexiveEquivalence.stalkMapOfHom_smul, h₁, smul_smul]

/-- Restriction along equal morphisms is the identity on generic stalks. -/
lemma E_congr {a b : X ⟶ X} [IsOpenImmersion a] [IsOpenImmersion b] [IsDominant a] [IsDominant b]
    (h : a = b) (L : X.Modules) (m : (L.restrict a).presheaf.stalk (genericPoint X)) :
    genericStalkRestrictAddEquiv b L
        (stalkMapOfHom ((Scheme.Modules.restrictFunctorCongr h).hom.app L) (genericPoint X) m) =
      genericStalkRestrictAddEquiv a L m := by
  subst h
  obtain ⟨V, hV, t, rfl⟩ := (L.restrict a).presheaf.exists_germ_eq m
  set t' := Scheme.Modules.Hom.app ((Scheme.Modules.restrictFunctorCongr (rfl : a = a)).hom.app L) V t
  have h0 : stalkMapOfHom ((Scheme.Modules.restrictFunctorCongr (rfl : a = a)).hom.app L) (genericPoint X)
      ((L.restrict a).presheaf.germ V (genericPoint X) hV t) =
      (L.restrict a).presheaf.germ V (genericPoint X) hV t' :=
    stalkMapOfHom_germ _ _ _ _ _
  rw [h0]
  have ht : t' = t := by
    change Scheme.Modules.Hom.app ((Scheme.Modules.restrictFunctorCongr (rfl : a = a)).hom.app L) V t = t
    rw [Scheme.Modules.restrictFunctorCongr_hom_app_app]
    simp
    rfl
  rw [ht]

/-- The inverse identification is semilinear. -/
lemma E_symm_smul {j : X ⟶ X} [IsOpenImmersion j] [IsDominant j] (L : X.Modules)
    (r : X.functionField) (v : L.presheaf.stalk (genericPoint X)) :
    (genericStalkRestrictAddEquiv j L).symm (r • v) =
      Stacks.Chow.functionFieldEquiv_openImmersion j r • (genericStalkRestrictAddEquiv j L).symm v := by
  apply (genericStalkRestrictAddEquiv j L).injective
  rw [AddEquiv.apply_symm_apply, genericStalkRestrictAddEquiv_smul, AddEquiv.apply_symm_apply]

end RamanujanWeil.B6

#print axioms RamanujanWeil.B6.stalk_restrictCompose
