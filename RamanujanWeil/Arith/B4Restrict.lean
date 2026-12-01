import RamanujanWeil.Arith.B4Hom
import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.RestrictMeromorphic

/-!
# Coordinates of restricted sections (bridge B4, part 3)

For a dominant open immersion `j : U ⟶ X` of integral locally Noetherian schemes (e.g. an
automorphism), an invertible `L` on `X` with regular meromorphic section `s`, and a global
section `t` of `L`, the coordinate of `t|_U` against the restricted section `s|_U` is `j^♯` of the
coordinate of `t` (`genericCoord_restrict`).
-/

universe u

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

namespace RamanujanWeil.B4

open Stacks.Zeta Stacks.AlgebraicGeometry.ReflexiveModules

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] [IsIntegral U] [IsIntegral X]
  [IsDominant j] [IsLocallyNoetherian U] [IsLocallyNoetherian X]
  (L : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  (s : MeromorphicSection X.sheaf L) (hs : IsRegularMeromorphicSection X.sheaf L s)

lemma genericPoint_mem_image_top : genericPoint X ∈ j ''ᵁ (⊤ : U.Opens) := by
  rw [← genericPoint_eq_of_isOpenImmersion j]
  exact ⟨genericPoint U, trivial, rfl⟩

/-- Germs correspond under the identification of generic stalks. -/
lemma genericStalkRestrictAddEquiv_germ (t : Γ(L, j ''ᵁ ⊤)) :
    genericStalkRestrictAddEquiv j L
        ((L.restrict j).presheaf.germ ⊤ (genericPoint U) trivial t) =
      L.presheaf.germ (j ''ᵁ ⊤) (genericPoint X) (genericPoint_mem_image_top j) t := by
  rw [genericStalkRestrictAddEquiv_apply]
  have hg := ConcreteCategory.congr_hom
    (Scheme.Modules.germ_restrictStalkNatIso_hom_app j (genericPoint U) L
      (U := ⊤) trivial) t
  change (L.presheaf.stalkCongr
    (Inseparable.of_eq (genericPoint_eq_of_isOpenImmersion j))).hom
      (Stacks.AlgebraicGeometry.ReflexiveEquivalence.restrictStalkHom j L (genericPoint U)
        ((L.restrict j).presheaf.germ ⊤ (genericPoint U) trivial t)) = _
  have hg' : Stacks.AlgebraicGeometry.ReflexiveEquivalence.restrictStalkHom j L (genericPoint U)
      ((L.restrict j).presheaf.germ ⊤ (genericPoint U) trivial t) =
      L.presheaf.germ (j ''ᵁ ⊤) (j (genericPoint U)) (by simp) t := hg
  rw [hg', TopCat.Presheaf.stalkCongr_hom]
  exact ConcreteCategory.congr_hom (L.presheaf.germ_stalkSpecializes
    (U := j ''ᵁ ⊤) (y := j (genericPoint U)) (by simp) _) t

variable [AlgebraicGeometry.SheafOfModules.IsInvertible U.sheaf.obj U.ringCatSheaf.property
  (L.restrict j)]

/-- **Coordinates of restricted sections.** -/
theorem genericCoord_restrict (t : Γ(L, ⊤)) :
    genericCoord U (L.restrict j) (restrictMeromorphicSection j L s)
        (isRegularMeromorphicSection_restrictMeromorphicSection j L s hs)
        (show Γ(L.restrict j, ⊤) from L.presheaf.map (homOfLE le_top).op t) =
      Stacks.Chow.functionFieldEquiv_openImmersion j (genericCoord X L s hs t) := by
  apply (genericBasisEquiv U (L.restrict j) _
    (isRegularMeromorphicSection_restrictMeromorphicSection j L s hs)).injective
  rw [genericBasisEquiv_apply, ← genericCoord_spec, genericBasisEquiv_apply]
  apply (genericStalkRestrictAddEquiv j L).injective
  rw [genericStalkRestrictAddEquiv_germ, genericStalkRestrictAddEquiv_smul,
    show genericValue U (L.restrict j) (restrictMeromorphicSection j L s) =
      (genericStalkRestrictAddEquiv j L).symm (meromorphicGenericValue X L s) from
      meromorphicGenericValue_restrictMeromorphicSection j L s,
    AddEquiv.apply_symm_apply, ← genericValue, ← genericCoord_spec]
  exact ConcreteCategory.congr_hom (L.presheaf.germ_res (homOfLE le_top) (genericPoint X)
    (genericPoint_mem_image_top j)) t

end RamanujanWeil.B4

#print axioms RamanujanWeil.B4.genericCoord_restrict
