import RamanujanWeil.Arith.C14Trans
import RamanujanWeil.Arith.C8FrobLine
import RamanujanWeil.Arith.DeuringG7ThetaJTwist

/-!
# C15 — the pulled-back datum, and `Ξ : ψ_A^*(L ⊠ L') ≅ L ⊠ L'`

* `pullDatum`: for any `τX ≫ f = f ≫ τY` (no commutation with the twists needed) and
  `Ξ : τX^*E ≅ M`, a Galois datum with module `M` (by construction) and
  `descF(τY^*N) ≅ pullDatum` (`descF_pull_pullDatum`).
* `exists_Ξ`: the twisted Frobenius `ψ_A = ΨJ ×_F ΨJ'` fixes `L ⊠ L'` up to isomorphism.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Descent Opposite
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe v u

noncomputable section

namespace RamanujanWeil.C11

open RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois

variable {G : Type v} [Group G] [Finite G] {X Y : Scheme.{u}} (f : X ⟶ Y)
  (a : Gᵐᵒᵖ →* Aut (Over.mk f))

/-- **The pulled-back datum**, moved to the module `M` along `Ξ`. -/
def pullDatum (τX : X ⟶ X) (τY : Y ⟶ Y) (w : τX ≫ f = f ≫ τY)
    (N : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory)
    (E : GaloisDescentData G f a) (ε : (descF f a).obj N ≅ E) (M : X.Modules)
    (hM : M.IsQuasicoherent) (Ξ : (Scheme.Modules.pullback τX).obj E.module ≅ M) :
    GaloisDescentData G f a :=
  RamanujanWeil.C9.transportData f a
    ((galoisDescentFunctor G f a).obj ((QuasicoherentDescentData.pullFunctor (selfHom f τX τY w)).obj
      ((canonicalDescentFunctor (galoisFamily f)).obj N))) hM
    ((Scheme.Modules.pullback τX).mapIso
      (⟨ε.hom.hom, ε.inv.hom, congrArg GaloisDescentData.Hom.hom ε.hom_inv_id,
        congrArg GaloisDescentData.Hom.hom ε.inv_hom_id⟩ : ((descF f a).obj N).module ≅ E.module) ≪≫ Ξ)

theorem pullDatum_module (τX : X ⟶ X) (τY : Y ⟶ Y) (w : τX ≫ f = f ≫ τY)
    (N : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory)
    (E : GaloisDescentData G f a) (ε : (descF f a).obj N ≅ E) (M : X.Modules)
    (hM : M.IsQuasicoherent) (Ξ : (Scheme.Modules.pullback τX).obj E.module ≅ M) :
    (pullDatum f a τX τY w N E ε M hM Ξ).module = M := rfl

/-- **`τY^*N` descends to the pulled-back datum.** -/
theorem descF_pull_pullDatum (τX : X ⟶ X) (τY : Y ⟶ Y) (w : τX ≫ f = f ≫ τY)
    (N : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory)
    (E : GaloisDescentData G f a) (ε : (descF f a).obj N ≅ E) (M : X.Modules)
    (hM : M.IsQuasicoherent) (Ξ : (Scheme.Modules.pullback τX).obj E.module ≅ M) :
    Nonempty ((descF f a).obj ((Stacks.Modules.pullbackQcoh τY).obj N) ≅
      pullDatum f a τX τY w N E ε M hM Ξ) :=
  ⟨(galoisDescentFunctor G f a).mapIso
      ((QuasicoherentDescentData.canonicalDescentFunctorCompPullFunctorIsoOver
        (selfHom f τX τY w)).app N).symm ≪≫
    RamanujanWeil.C9.transportIso f a _ hM _⟩

end RamanujanWeil.C11

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  RamanujanWeil.Arith.Deuring.Geom.G7

open scoped Classical

variable {K : Type u} [Field K] [Fintype K] {W₀ W₁ : WeierstrassCurve K} [W₀.IsElliptic]
  [W₁.IsElliptic] (S : Jac.JacSite W₀) (S₁ : Jac.JacSite W₁)

/-- The twisted Frobenius `ψ_A = ΨJ ×_F ΨJ'` of `J × J'`. -/
abbrev ψA : (S.J ⊗ S₁.J).left ≅ (S.J ⊗ S₁.J).left :=
  ThetaJ.tensorTwist (ThetaJ.isTwist_J S) (ThetaJ.isTwist_J S₁)

/-- **`ψ_A^*(L ⊠ L') ≅ L ⊠ L'`.** -/
theorem exists_Ξ {N : ℕ} (LD : LineWithDivisor S.J.hom (DJ W₀ S N))
    (LD₁ : LineWithDivisor S₁.J.hom (DJ W₁ S₁ N)) :
    Nonempty ((Scheme.Modules.pullback (ψA S S₁).hom).obj
        (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) ≅
      externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) := by
  obtain ⟨Φ⟩ := exists_iso_LD_of_fix W₀ S (Descent.ΨJ S)
    (twist_fix_eJ W₀ S (asIso (Descent.ΨJ S)) (ThetaJ.isTwist_J S).one) LD
  obtain ⟨Φ₁⟩ := exists_iso_LD_of_fix W₁ S₁ (Descent.ΨJ S₁)
    (twist_fix_eJ W₁ S₁ (asIso (Descent.ΨJ S₁)) (ThetaJ.isTwist_J S₁).one) LD₁
  haveI h1 : IsIso (Scheme.Modules.pullbackForm LD.L (Descent.ΨJ S) Φ.hom) := by
    unfold Scheme.Modules.pullbackForm; infer_instance
  haveI h2 : IsIso (Scheme.Modules.pullbackForm LD₁.L (Descent.ΨJ S₁) Φ₁.hom) := by
    unfold Scheme.Modules.pullbackForm; infer_instance
  exact ⟨@asIso _ _ _ _ _ (isIso_prodHom S.J.hom S₁.J.hom LD.L LD₁.L (ψA S S₁).hom (Descent.ΨJ S)
    (Descent.ΨJ S₁) (ThetaJ.tensorTwist_fst _ _) (ThetaJ.tensorTwist_snd _ _)
    (Scheme.Modules.pullbackForm LD.L _ Φ.hom) (Scheme.Modules.pullbackForm LD₁.L _ Φ₁.hom))⟩

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge
