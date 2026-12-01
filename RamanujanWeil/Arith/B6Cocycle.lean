import RamanujanWeil.Arith.B6Lin
import RamanujanWeil.Arith.B6Pull

/-!
# B6 — the product cocycle

If the factor maps on `X` and `Y` compose up to the scalars `c` and `c⁻¹`, the product descent
maps on `X ×_S Y` compose exactly (`prodHom_cocycle`): `prodHom_comp`, then the scalars cancel
(`prodHom_smul_inv`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace RamanujanWeil.B6

open Stacks.Tag01VSPullbackTensor

variable {X Y S : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S) (F : X.Modules) (G : Y.Modules)

/-- `prodHom` along equal maps. -/
theorem prodHom_congr {m m' : pullback p q ⟶ pullback p q} {a a' : X ⟶ X} {b b' : Y ⟶ Y}
    (hm : m = m') (ha : a = a') (hb : b = b')
    (hF : m ≫ pullback.fst p q = pullback.fst p q ≫ a)
    (hG : m ≫ pullback.snd p q = pullback.snd p q ≫ b)
    (hF' : m' ≫ pullback.fst p q = pullback.fst p q ≫ a')
    (hG' : m' ≫ pullback.snd p q = pullback.snd p q ≫ b')
    (ψF : (Scheme.Modules.pullback a').obj F ⟶ F) (ψG : (Scheme.Modules.pullback b').obj G ⟶ G) :
    prodHom p q F G m a b hF hG ((Scheme.Modules.pullbackCongr ha).hom.app F ≫ ψF)
        ((Scheme.Modules.pullbackCongr hb).hom.app G ≫ ψG) =
      (Scheme.Modules.pullbackCongr hm).hom.app _ ≫ prodHom p q F G m' a' b' hF' hG' ψF ψG := by
  subst hm ha hb
  simp only [Scheme.Modules.pullbackCongr_refl_app, Category.id_comp]

variable {F G} in
/-- **The product cocycle.** -/
theorem prodHom_cocycle (R : Type u) [CommRing R]
    (πX : X ⟶ Spec (.of R)) (πY : Y ⟶ Spec (.of R)) (π : pullback p q ⟶ Spec (.of R))
    (hX : pullback.fst p q ≫ πX = π) (hY : pullback.snd p q ≫ πY = π)
    {m₁ m₂ m₃ : pullback p q ⟶ pullback p q} {a₁ a₂ a₃ : X ⟶ X} {b₁ b₂ b₃ : Y ⟶ Y}
    (hm : m₁ ≫ m₂ = m₃) (ha : a₁ ≫ a₂ = a₃) (hb : b₁ ≫ b₂ = b₃)
    (hF₁ : m₁ ≫ pullback.fst p q = pullback.fst p q ≫ a₁)
    (hG₁ : m₁ ≫ pullback.snd p q = pullback.snd p q ≫ b₁)
    (hF₂ : m₂ ≫ pullback.fst p q = pullback.fst p q ≫ a₂)
    (hG₂ : m₂ ≫ pullback.snd p q = pullback.snd p q ≫ b₂)
    (hF₃ : m₃ ≫ pullback.fst p q = pullback.fst p q ≫ a₃)
    (hG₃ : m₃ ≫ pullback.snd p q = pullback.snd p q ≫ b₃)
    (ψF₁ : (Scheme.Modules.pullback a₁).obj F ⟶ F) (ψG₁ : (Scheme.Modules.pullback b₁).obj G ⟶ G)
    (ψF₂ : (Scheme.Modules.pullback a₂).obj F ⟶ F) (ψG₂ : (Scheme.Modules.pullback b₂).obj G ⟶ G)
    (ψF₃ : (Scheme.Modules.pullback a₃).obj F ⟶ F) (ψG₃ : (Scheme.Modules.pullback b₃).obj G ⟶ G)
    (c : Rˣ) :
    letI : Linear R X.Modules := AlgebraicGeometry.modulesLinear R (Over.mk πX)
    letI : Linear R Y.Modules := AlgebraicGeometry.modulesLinear R (Over.mk πY)
    (Scheme.Modules.pullbackComp a₁ a₂).inv.app F ≫ (Scheme.Modules.pullback a₁).map ψF₂ ≫ ψF₁ =
        (Scheme.Modules.pullbackCongr ha).hom.app F ≫ ((c : R) • ψF₃) →
    (Scheme.Modules.pullbackComp b₁ b₂).inv.app G ≫ (Scheme.Modules.pullback b₁).map ψG₂ ≫ ψG₁ =
        (Scheme.Modules.pullbackCongr hb).hom.app G ≫ (((c⁻¹ : Rˣ) : R) • ψG₃) →
    (Scheme.Modules.pullbackComp m₁ m₂).inv.app (externalTensorProduct p q F G) ≫
        (Scheme.Modules.pullback m₁).map (prodHom p q F G m₂ a₂ b₂ hF₂ hG₂ ψF₂ ψG₂) ≫
        prodHom p q F G m₁ a₁ b₁ hF₁ hG₁ ψF₁ ψG₁ =
      (Scheme.Modules.pullbackCongr hm).hom.app _ ≫ prodHom p q F G m₃ a₃ b₃ hF₃ hG₃ ψF₃ ψG₃ := by
  letI : Linear R X.Modules := AlgebraicGeometry.modulesLinear R (Over.mk πX)
  letI : Linear R Y.Modules := AlgebraicGeometry.modulesLinear R (Over.mk πY)
  intro hψF hψG
  rw [prodHom_comp, hψF, hψG, prodHom_congr p q F G hm ha hb _ _ hF₃ hG₃,
    prodHom_smul_inv p q R F G πX πY π hX hY]

end RamanujanWeil.B6

