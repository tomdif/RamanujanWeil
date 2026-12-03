import RamanujanWeil.Arith.B6Cocycle

/-!
# C10 — commuting product factor maps

From commutation of the factor maps on each factor, the product descent maps commute
(`prodHom_comm`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace RamanujanWeil.B6

variable {X Y S : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S) (F : X.Modules) (G : Y.Modules)

/-- **Commuting product factor maps.** -/
theorem prodHom_comm {m₁ m₂ n₁ n₂ : pullback p q ⟶ pullback p q} {a₁ a₂ c₁ c₂ : X ⟶ X}
    {b₁ b₂ d₁ d₂ : Y ⟶ Y}
    (hF₁ : m₁ ≫ pullback.fst p q = pullback.fst p q ≫ a₁)
    (hG₁ : m₁ ≫ pullback.snd p q = pullback.snd p q ≫ b₁)
    (hF₂ : m₂ ≫ pullback.fst p q = pullback.fst p q ≫ a₂)
    (hG₂ : m₂ ≫ pullback.snd p q = pullback.snd p q ≫ b₂)
    (kF₁ : n₁ ≫ pullback.fst p q = pullback.fst p q ≫ c₁)
    (kG₁ : n₁ ≫ pullback.snd p q = pullback.snd p q ≫ d₁)
    (kF₂ : n₂ ≫ pullback.fst p q = pullback.fst p q ≫ c₂)
    (kG₂ : n₂ ≫ pullback.snd p q = pullback.snd p q ≫ d₂)
    (hm : m₁ ≫ m₂ = n₁ ≫ n₂) (ha : a₁ ≫ a₂ = c₁ ≫ c₂) (hb : b₁ ≫ b₂ = d₁ ≫ d₂)
    (ψF₁ : (Scheme.Modules.pullback a₁).obj F ⟶ F) (ψF₂ : (Scheme.Modules.pullback a₂).obj F ⟶ F)
    (χF₁ : (Scheme.Modules.pullback c₁).obj F ⟶ F) (χF₂ : (Scheme.Modules.pullback c₂).obj F ⟶ F)
    (ψG₁ : (Scheme.Modules.pullback b₁).obj G ⟶ G) (ψG₂ : (Scheme.Modules.pullback b₂).obj G ⟶ G)
    (χG₁ : (Scheme.Modules.pullback d₁).obj G ⟶ G) (χG₂ : (Scheme.Modules.pullback d₂).obj G ⟶ G)
    (eF : (Scheme.Modules.pullbackComp a₁ a₂).inv.app F ≫ (Scheme.Modules.pullback a₁).map ψF₂ ≫ ψF₁ =
      (Scheme.Modules.pullbackCongr ha).hom.app F ≫
        (Scheme.Modules.pullbackComp c₁ c₂).inv.app F ≫ (Scheme.Modules.pullback c₁).map χF₂ ≫ χF₁)
    (eG : (Scheme.Modules.pullbackComp b₁ b₂).inv.app G ≫ (Scheme.Modules.pullback b₁).map ψG₂ ≫ ψG₁ =
      (Scheme.Modules.pullbackCongr hb).hom.app G ≫
        (Scheme.Modules.pullbackComp d₁ d₂).inv.app G ≫ (Scheme.Modules.pullback d₁).map χG₂ ≫ χG₁) :
    (Scheme.Modules.pullbackComp m₁ m₂).inv.app (externalTensorProduct p q F G) ≫
        (Scheme.Modules.pullback m₁).map (prodHom p q F G m₂ a₂ b₂ hF₂ hG₂ ψF₂ ψG₂) ≫
        prodHom p q F G m₁ a₁ b₁ hF₁ hG₁ ψF₁ ψG₁ =
      (Scheme.Modules.pullbackCongr hm).hom.app _ ≫
        (Scheme.Modules.pullbackComp n₁ n₂).inv.app (externalTensorProduct p q F G) ≫
        (Scheme.Modules.pullback n₁).map (prodHom p q F G n₂ c₂ d₂ kF₂ kG₂ χF₂ χG₂) ≫
        prodHom p q F G n₁ c₁ d₁ kF₁ kG₁ χF₁ χG₁ := by
  rw [prodHom_comp, prodHom_comp, eF, eG]
  exact prodHom_congr p q F G hm ha hb _ _ _ _ _ _

end RamanujanWeil.B6

