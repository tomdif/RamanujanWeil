import RamanujanWeil.Arith.B6ProdComp
import StacksFrontier.AlgebraicGeometry.ExternalTensorPullback.ComparisonSections
import StacksFrontier.AlgebraicGeometry.PullbackSections.Affine

/-!
# B7 — the product descent map on pulled-back sections

`xFac` sends the pullback along `m` of the pullback along `f` of `t` to the pullback along `f` of
`ψ(a^* t)` (`xFac_mpu`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace RamanujanWeil.B6

open Stacks.Tag01VSPullbackTensor

/-- The pullback of a global section, as a global section. -/
noncomputable abbrev mpu {Z T : Scheme.{u}} (f : Z ⟶ T) (F : T.Modules) (t : Γ(F, ⊤)) :
    Γ((Scheme.Modules.pullback f).obj F, ⊤) :=
  modulesPullbackUnit f F ⊤ t

/-- `pullbackCongr` on pulled-back sections. -/
theorem pullbackCongr_hom_mpu {Z T : Scheme.{u}} {u' v : Z ⟶ T} (h : u' = v) (F : T.Modules)
    (t : Γ(F, ⊤)) :
    Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr h).hom.app F) ⊤ (mpu u' F t) =
      mpu v F t := by
  subst h
  rfl

/-- The forward `pullbackComp` on pulled-back sections. -/
theorem pullbackComp_hom_mpu {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z) (M : Z.Modules)
    (s : Γ(M, ⊤)) :
    Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp g h).hom.app M) ⊤
        (mpu g ((Scheme.Modules.pullback h).obj M) (mpu h M s)) = mpu (g ≫ h) M s := by
  have e := modulesPullbackUnit_pullbackComp_inv g h M ⊤ s
  have e2 : Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp g h).hom.app M) ⊤
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp g h).inv.app M) ⊤ (mpu (g ≫ h) M s)) =
      mpu (g ≫ h) M s := by
    change Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp g h).inv.app M ≫
      (Scheme.Modules.pullbackComp g h).hom.app M) ⊤ _ = _
    rw [Iso.inv_hom_id_app]
    rfl
  exact (congrArg _ e).symm.trans e2

/-- Unit naturality on pulled-back sections. -/
theorem pullback_map_mpu {Z T : Scheme.{u}} (f : Z ⟶ T) {F G : T.Modules} (φ : F ⟶ G)
    (t : Γ(F, ⊤)) :
    Scheme.Modules.Hom.app ((Scheme.Modules.pullback f).map φ) ⊤ (mpu f F t) =
      mpu f G (Scheme.Modules.Hom.app φ ⊤ t) :=
  Scheme.Modules.unit_app_val_app_naturality f φ ⊤ t

/-- **The factor map on pulled-back sections.** -/
theorem xFac_mpu {Z T : Scheme.{u}} (f : Z ⟶ T) (m : Z ⟶ Z) (a : T ⟶ T) (h : m ≫ f = f ≫ a)
    (F : T.Modules) (ψ : (Scheme.Modules.pullback a).obj F ⟶ F) (t : Γ(F, ⊤)) :
    Scheme.Modules.Hom.app (Scheme.Modules.xFac f m a h F ψ) ⊤
        (mpu m ((Scheme.Modules.pullback f).obj F) (mpu f F t)) =
      mpu f F (Scheme.Modules.Hom.app ψ ⊤ (mpu a F t)) := by
  have h1 := pullbackComp_hom_mpu m f F t
  have h2 := pullbackCongr_hom_mpu h F t
  have h3 := modulesPullbackUnit_pullbackComp_inv f a F ⊤ t
  have h4 := pullback_map_mpu f ψ (mpu a F t)
  unfold Scheme.Modules.xFac
  change Scheme.Modules.Hom.app ((Scheme.Modules.pullback f).map ψ) ⊤
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp f a).inv.app F) ⊤
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr h).hom.app F) ⊤
        (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp m f).hom.app F) ⊤
          (mpu m ((Scheme.Modules.pullback f).obj F) (mpu f F t))))) = _
  rw [h1, h2]
  erw [h3]
  exact h4

open Stacks.SheafOfModules.TensorStalkRingedSpace in
/-- `tmap` on a pure tensor of sections. -/
theorem tmap_tensorSec {X Y S : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S)
    {A A' B B' : (pullback p q).Modules} (x : A ⟶ A') (y : B ⟶ B') (U : (pullback p q).Opens)
    (s : Γ(A, U)) (t : Γ(B, U)) :
    Scheme.Modules.Hom.app (tmap p q x y) U
        (toTensorSheafSection (pullback p q).toRingedSpace A B (op U) (s ⊗ₜ t)) =
      toTensorSheafSection (pullback p q).toRingedSpace A' B' (op U)
        (Scheme.Modules.Hom.app x U s ⊗ₜ Scheme.Modules.Hom.app y U t) :=
  Stacks.RingedSpace.tensorSheaf_map_unit_tmul (pullback p q).toRingedSpace x y (op U) s t

open Stacks.SheafOfModules.TensorStalkRingedSpace in
/-- **The product descent map on a pulled-back pure tensor.** -/
theorem prodHom_mpu {X Y S : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S) (F : X.Modules) (G : Y.Modules)
    (m : pullback p q ⟶ pullback p q) (a : X ⟶ X) (b : Y ⟶ Y)
    (hF : m ≫ pullback.fst p q = pullback.fst p q ≫ a)
    (hG : m ≫ pullback.snd p q = pullback.snd p q ≫ b)
    (ψF : (Scheme.Modules.pullback a).obj F ⟶ F) (ψG : (Scheme.Modules.pullback b).obj G ⟶ G)
    (s : Γ(F, ⊤)) (t : Γ(G, ⊤)) :
    Scheme.Modules.Hom.app (prodHom p q F G m a b hF hG ψF ψG) ⊤
        (mpu m (externalTensorProduct p q F G)
          (toTensorSheafSection (pullback p q).toRingedSpace _ _ (op ⊤)
            (mpu (pullback.fst p q) F s ⊗ₜ mpu (pullback.snd p q) G t))) =
      toTensorSheafSection (pullback p q).toRingedSpace _ _ (op ⊤)
        (mpu (pullback.fst p q) F (Scheme.Modules.Hom.app ψF ⊤ (mpu a F s)) ⊗ₜ
          mpu (pullback.snd p q) G (Scheme.Modules.Hom.app ψG ⊤ (mpu b G t))) := by
  have h1 := schemePullbackTensorIso_hom_modulesPullbackUnit m
    ((Scheme.Modules.pullback (pullback.fst p q)).obj F)
    ((Scheme.Modules.pullback (pullback.snd p q)).obj G) ⊤
    (mpu (pullback.fst p q) F s) (mpu (pullback.snd p q) G t)
  refine (congrArg (Scheme.Modules.Hom.app (tmap p q
    (Scheme.Modules.xFac (pullback.fst p q) m a hF F ψF)
    (Scheme.Modules.xFac (pullback.snd p q) m b hG G ψG)) ⊤) h1).trans ?_
  refine (tmap_tensorSec p q _ _ ⊤ _ _).trans ?_
  rw [xFac_mpu, xFac_mpu]

end RamanujanWeil.B6


