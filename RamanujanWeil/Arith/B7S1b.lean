import RamanujanWeil.Arith.B7S1a
import StacksFrontier.AlgebraicGeometry.DerivedGlobalSectionsHomUnit

/-!
# B7 — morphisms out of the structure sheaf are global sections

`s ↦ s(1)` is a bijection `Hom(𝒪_Z, M) ≃ Γ(Z, M)` (P0), and `h ↦ h(f^* 1)` is a bijection
`Hom(f^* 𝒪_Y, F) ≃ Γ(X, F)` (P2).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace RamanujanWeil.B6

/-- **P0.** -/
theorem eval_one_bijective (Z : Scheme.{u}) (M : Z.Modules) :
    Function.Bijective (fun s : SheafOfModules.unit Z.ringCatSheaf ⟶ M =>
      Scheme.Modules.Hom.app s ⊤ (1 : Z.ringCatSheaf.obj.obj (op ⊤))) := by
  have hb := AlgebraicGeometry.bijective_globalSectionsOverOne_comp (A := Γ(Z, ⊤)) Z.toSpecΓ M
  have he : Function.Bijective (fun g : ModuleCat.of Γ(Z, ⊤) Γ(Z, ⊤) ⟶
      (AlgebraicGeometry.globalSectionsOver Z.toSpecΓ).obj M => g.hom 1) := by
    refine ⟨fun g g' h => ModuleCat.hom_ext (LinearMap.ext_ring h), fun m =>
      ⟨ModuleCat.homOfElement _ m, one_smul _ m⟩⟩
  have hc := he.comp hb
  have heq : ∀ s : SheafOfModules.unit Z.ringCatSheaf ⟶ M,
      ((fun g : ModuleCat.of Γ(Z, ⊤) Γ(Z, ⊤) ⟶
        (AlgebraicGeometry.globalSectionsOver Z.toSpecΓ).obj M => g.hom 1) ∘
        (fun s : SheafOfModules.unit Z.ringCatSheaf ⟶ M =>
          AlgebraicGeometry.globalSectionsOverOne Z.toSpecΓ ≫
            (AlgebraicGeometry.globalSectionsOver Z.toSpecΓ).map s)) s =
      Scheme.Modules.Hom.app s ⊤ (1 : Z.ringCatSheaf.obj.obj (op ⊤)) := fun s => by
    simp only [Function.comp_apply, AlgebraicGeometry.globalSectionsOverOne, ModuleCat.hom_comp,
      LinearMap.comp_apply]
    erw [ModuleCat.homOfElement_apply, one_smul]
    rfl
  refine ⟨fun s s' h => hc.1 ((heq s).trans (h.trans (heq s').symm)), fun m => ?_⟩
  obtain ⟨s, hs⟩ := hc.2 m
  exact ⟨s, (heq s).symm.trans hs⟩

/-- **P2.** -/
theorem eval_pullUnit_bijective {X Y : Scheme.{u}} (f : X ⟶ Y) (F : X.Modules) :
    Function.Bijective (fun h : (Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ⟶ F =>
      Scheme.Modules.Hom.app h ⊤
        (mpu f (SheafOfModules.unit Y.ringCatSheaf) (1 : Y.ringCatSheaf.obj.obj (op ⊤)))) := by
  have h0 := eval_one_bijective Y ((Scheme.Modules.pushforward f).obj F)
  have h1 := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
    (SheafOfModules.unit Y.ringCatSheaf) F).bijective
  exact h0.comp h1

end RamanujanWeil.B6

