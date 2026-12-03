import RamanujanWeil.Arith.B6Compose
import RamanujanWeil.Arith.B4Restrict

/-!
# Generic stalks of restriction composites (bridge B6, part 4)

For dominant open immersions of integral schemes, the identification of generic stalks along a
restriction (`genericStalkRestrictAddEquiv`) sends germs to germs over any open (`E_germ`), and is
natural in the module (`E_natural`).
-/

universe u

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

namespace RamanujanWeil.B6

open Stacks.AlgebraicGeometry.ReflexiveModules

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] [IsIntegral U] [IsIntegral X]
  [IsDominant j]

/-- Germs correspond under the generic-stalk identification, over any open. -/
lemma E_germ (L : X.Modules) (V : U.Opens) (hV : genericPoint U ∈ V) (t : Γ(L, j ''ᵁ V)) :
    genericStalkRestrictAddEquiv j L ((L.restrict j).presheaf.germ V (genericPoint U) hV t) =
      L.presheaf.germ (j ''ᵁ V) (genericPoint X)
        (by rw [← genericPoint_eq_of_isOpenImmersion j]; exact ⟨_, hV, rfl⟩) t := by
  rw [genericStalkRestrictAddEquiv_apply]
  have hg : Stacks.AlgebraicGeometry.ReflexiveEquivalence.restrictStalkHom j L (genericPoint U)
      ((L.restrict j).presheaf.germ V (genericPoint U) hV t) =
      L.presheaf.germ (j ''ᵁ V) (j (genericPoint U)) ⟨_, hV, rfl⟩ t :=
    ConcreteCategory.congr_hom
      (Scheme.Modules.germ_restrictStalkNatIso_hom_app j (genericPoint U) L (U := V) hV) t
  change (L.presheaf.stalkCongr
    (Inseparable.of_eq (genericPoint_eq_of_isOpenImmersion j))).hom
      (Stacks.AlgebraicGeometry.ReflexiveEquivalence.restrictStalkHom j L (genericPoint U)
        ((L.restrict j).presheaf.germ V (genericPoint U) hV t)) = _
  rw [hg, TopCat.Presheaf.stalkCongr_hom]
  exact ConcreteCategory.congr_hom (L.presheaf.germ_stalkSpecializes
    (U := j ''ᵁ V) (y := j (genericPoint U)) ⟨_, hV, rfl⟩ _) t

/-- **Naturality** of the generic-stalk identification. -/
lemma E_natural {L N : X.Modules} (φ : L ⟶ N) (m : (L.restrict j).presheaf.stalk (genericPoint U)) :
    genericStalkRestrictAddEquiv j N
        (stalkMapOfHom ((Scheme.Modules.restrictFunctor j).map φ) (genericPoint U) m) =
      stalkMapOfHom φ (genericPoint X) (genericStalkRestrictAddEquiv j L m) := by
  obtain ⟨V, hV, t, rfl⟩ := (L.restrict j).presheaf.exists_germ_eq m
  erw [stalkMapOfHom_germ]
  erw [E_germ, E_germ]
  erw [stalkMapOfHom_germ]
  rfl

end RamanujanWeil.B6
