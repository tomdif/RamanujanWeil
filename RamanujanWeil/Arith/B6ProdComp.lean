import RamanujanWeil.Arith.B6Datum
import RamanujanWeil.Arith.B6Compose
import StacksFrontier.AlgebraicGeometry.TwistMultTransport.Structural
import RamanujanWeil.Arith.B6Coherence
import StacksFrontier.AlgebraicGeometry.TwistMultCompat.Generic

/-!
# Composition law for the product descent isomorphisms (bridge B6, part 8)

`prodIso` of composites is the composite of `prodIso`s, through `pullbackComp`
(`prodIso_comp`), with the factor isomorphisms composed by `restrictCompose`.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace RamanujanWeil.B6

open Stacks.Tag01VSPullbackTensor

variable {X Y S : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S) (F : X.Modules) (G : Y.Modules)

/-- `schemePullbackTensorIso` is a component of Stacks' natural isomorphism. -/
lemma schemePullbackTensorIso_hom_eq {W W' : Scheme.{u}} (g : W ⟶ W') (A B : W'.Modules) :
    (schemePullbackTensorIso g A B).hom =
      (Stacks.PullbackTensorIso.pullbackTensorIso g.toLRSHom.toShHom).hom.app (A, B) := rfl

/-- The isomorphism `F|_{a₁ ≫ a₂} ≅ F` from `Φ₁ : F|_{a₁} ≅ F`, `Φ₂ : F|_{a₂} ≅ F`. -/
def restrictComposeIso (a₁ a₂ : X ⟶ X) [IsOpenImmersion a₁] [IsOpenImmersion a₂]
    (Φ₁ : F.restrict a₁ ≅ F) (Φ₂ : F.restrict a₂ ≅ F) : F.restrict (a₁ ≫ a₂) ≅ F :=
  (Scheme.Modules.restrictFunctorComp a₁ a₂).app F ≪≫
    (Scheme.Modules.restrictFunctor a₁).mapIso Φ₂ ≪≫ Φ₁

lemma restrictComposeIso_hom (a₁ a₂ : X ⟶ X) [IsOpenImmersion a₁] [IsOpenImmersion a₂]
    (Φ₁ : F.restrict a₁ ≅ F) (Φ₂ : F.restrict a₂ ≅ F) :
    (restrictComposeIso F a₁ a₂ Φ₁ Φ₂).hom =
      Scheme.Modules.restrictCompose a₁ a₂ F Φ₁.hom Φ₂.hom := rfl

/-- Tensor product of morphisms of sheaves of modules on `X ×_S Y`. -/
abbrev tmap {A A' B B' : (pullback p q).Modules} (x : A ⟶ A') (y : B ⟶ B') :
    ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨(pullback p q).toRingedSpace.presheaf, (pullback p q).toRingedSpace.IsSheaf⟩).obj A).obj B ⟶
    ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨(pullback p q).toRingedSpace.presheaf, (pullback p q).toRingedSpace.IsSheaf⟩).obj A').obj B' :=
  (Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor
    ⟨(pullback p q).toRingedSpace.presheaf, (pullback p q).toRingedSpace.IsSheaf⟩)).map
    (X := (A, B)) (Y := (A', B')) ((x, y) : (_, _) ⟶ (_, _))

/-- **The product descent map in normal form**: for `m : X ×_S Y ⟶ X ×_S Y` over automorphisms
`a, b` and maps `ψF : a^* F ⟶ F`, `ψG : b^* G ⟶ G`, the map `m^* (F ⊠ G) ⟶ F ⊠ G`. -/
def prodHom (m : pullback p q ⟶ pullback p q) (a : X ⟶ X) (b : Y ⟶ Y)
    (hF : m ≫ pullback.fst p q = pullback.fst p q ≫ a)
    (hG : m ≫ pullback.snd p q = pullback.snd p q ≫ b)
    (ψF : (Scheme.Modules.pullback a).obj F ⟶ F) (ψG : (Scheme.Modules.pullback b).obj G ⟶ G) :
    (Scheme.Modules.pullback m).obj (externalTensorProduct p q F G) ⟶ externalTensorProduct p q F G :=
  (schemePullbackTensorIso m ((Scheme.Modules.pullback (pullback.fst p q)).obj F)
      ((Scheme.Modules.pullback (pullback.snd p q)).obj G)).hom ≫
    tmap p q (Scheme.Modules.xFac (pullback.fst p q) m a hF F ψF)
      (Scheme.Modules.xFac (pullback.snd p q) m b hG G ψG)

lemma tmap_comp {A A' A'' B B' B'' : (pullback p q).Modules} (x : A ⟶ A') (x' : A' ⟶ A'')
    (y : B ⟶ B') (y' : B' ⟶ B'') : tmap p q x y ≫ tmap p q x' y' = tmap p q (x ≫ x') (y ≫ y') :=
  (Stacks.AlgebraicGeometry.TwistMultTransport.tensorSheafMap_comp _ x x' y y').symm


/-- The abstract shape of the composition law. -/
lemma comp_shape {C : Type*} [Category C] {O0 O1 O2 O3 O4 O5 O6 O7 : C}
    (pinv : O0 ⟶ O1) (pc : O1 ⟶ O0) (hpc : pinv ≫ pc = 𝟙 O0)
    (A : O1 ⟶ O2) (Tm : O2 ⟶ O3) (Am : O1 ⟶ O3) (hAm : Am = A ≫ Tm)
    (B : O3 ⟶ O4) (T1 : O4 ⟶ O5) (B' : O2 ⟶ O6) (Tx : O6 ⟶ O4)
    (n : Tm ≫ B = B' ≫ Tx) (Tpc : O6 ⟶ O7) (Tpci : O7 ⟶ O6) (hT : Tpc ≫ Tpci = 𝟙 O6)
    (P12 : O0 ⟶ O7) (c : (A ≫ B') ≫ Tpc = pc ≫ P12) (T12 : O7 ⟶ O5)
    (hx : Tpci ≫ Tx ≫ T1 = T12) :
    pinv ≫ Am ≫ B ≫ T1 = P12 ≫ T12 := by
  subst hAm
  calc pinv ≫ (A ≫ Tm) ≫ B ≫ T1 = pinv ≫ A ≫ B' ≫ (Tpc ≫ Tpci) ≫ Tx ≫ T1 := by
        rw [hT, Category.id_comp, ← reassoc_of% n]; simp
    _ = pinv ≫ ((A ≫ B') ≫ Tpc) ≫ Tpci ≫ Tx ≫ T1 := by simp
    _ = P12 ≫ T12 := by rw [c, Category.assoc, reassoc_of% hpc, hx]

set_option maxHeartbeats 2000000 in
variable {p q F G} in
/-- **Composition law of the product descent maps.** -/
theorem prodHom_comp (m₁ m₂ : pullback p q ⟶ pullback p q) (a₁ a₂ : X ⟶ X) (b₁ b₂ : Y ⟶ Y)
    (hF₁ : m₁ ≫ pullback.fst p q = pullback.fst p q ≫ a₁)
    (hG₁ : m₁ ≫ pullback.snd p q = pullback.snd p q ≫ b₁)
    (hF₂ : m₂ ≫ pullback.fst p q = pullback.fst p q ≫ a₂)
    (hG₂ : m₂ ≫ pullback.snd p q = pullback.snd p q ≫ b₂)
    (ψF₁ : (Scheme.Modules.pullback a₁).obj F ⟶ F) (ψF₂ : (Scheme.Modules.pullback a₂).obj F ⟶ F)
    (ψG₁ : (Scheme.Modules.pullback b₁).obj G ⟶ G) (ψG₂ : (Scheme.Modules.pullback b₂).obj G ⟶ G) :
    (Scheme.Modules.pullbackComp m₁ m₂).inv.app (externalTensorProduct p q F G) ≫
        (Scheme.Modules.pullback m₁).map (prodHom p q F G m₂ a₂ b₂ hF₂ hG₂ ψF₂ ψG₂) ≫
        prodHom p q F G m₁ a₁ b₁ hF₁ hG₁ ψF₁ ψG₁ =
      prodHom p q F G (m₁ ≫ m₂) (a₁ ≫ a₂) (b₁ ≫ b₂)
        (Scheme.Modules.h₁₂_eq _ m₁ m₂ a₁ a₂ hF₁ hF₂) (Scheme.Modules.h₁₂_eq _ m₁ m₂ b₁ b₂ hG₁ hG₂)
        ((Scheme.Modules.pullbackComp a₁ a₂).inv.app F ≫ (Scheme.Modules.pullback a₁).map ψF₂ ≫ ψF₁)
        ((Scheme.Modules.pullbackComp b₁ b₂).inv.app G ≫ (Scheme.Modules.pullback b₁).map ψG₂ ≫ ψG₁) := by
  have n := Stacks.AlgebraicGeometry.TwistMultCompat.comparison_tensorSheafMap_nat m₁
    (Scheme.Modules.xFac (pullback.fst p q) m₂ a₂ hF₂ F ψF₂)
    (Scheme.Modules.xFac (pullback.snd p q) m₂ b₂ hG₂ G ψG₂)
  have c := Stacks.AlgebraicGeometry.TwistMultTransport.comparison_pullbackComp_hom m₁ m₂ ((Scheme.Modules.pullback (pullback.fst p q)).obj F) ((Scheme.Modules.pullback (pullback.snd p q)).obj G)
  have hid : tmap p q ((Scheme.Modules.pullbackComp m₁ m₂).hom.app ((Scheme.Modules.pullback (pullback.fst p q)).obj F))
        ((Scheme.Modules.pullbackComp m₁ m₂).hom.app ((Scheme.Modules.pullback (pullback.snd p q)).obj G)) ≫
      tmap p q ((Scheme.Modules.pullbackComp m₁ m₂).inv.app ((Scheme.Modules.pullback (pullback.fst p q)).obj F))
        ((Scheme.Modules.pullbackComp m₁ m₂).inv.app ((Scheme.Modules.pullback (pullback.snd p q)).obj G)) = 𝟙 _ := by
    rw [tmap_comp, Iso.hom_inv_id_app, Iso.hom_inv_id_app]
    exact Stacks.AlgebraicGeometry.TwistMultTransport.tensorSheafMap_id _ _ _
  have hx : tmap p q ((Scheme.Modules.pullbackComp m₁ m₂).inv.app ((Scheme.Modules.pullback (pullback.fst p q)).obj F))
        ((Scheme.Modules.pullbackComp m₁ m₂).inv.app ((Scheme.Modules.pullback (pullback.snd p q)).obj G)) ≫
      tmap p q ((Scheme.Modules.pullback m₁).map (Scheme.Modules.xFac (pullback.fst p q) m₂ a₂ hF₂ F ψF₂))
        ((Scheme.Modules.pullback m₁).map (Scheme.Modules.xFac (pullback.snd p q) m₂ b₂ hG₂ G ψG₂)) ≫
      tmap p q (Scheme.Modules.xFac (pullback.fst p q) m₁ a₁ hF₁ F ψF₁)
        (Scheme.Modules.xFac (pullback.snd p q) m₁ b₁ hG₁ G ψG₁) =
      tmap p q (Scheme.Modules.xFac (pullback.fst p q) (m₁ ≫ m₂) (a₁ ≫ a₂)
          (Scheme.Modules.h₁₂_eq _ m₁ m₂ a₁ a₂ hF₁ hF₂) F
          ((Scheme.Modules.pullbackComp a₁ a₂).inv.app F ≫ (Scheme.Modules.pullback a₁).map ψF₂ ≫ ψF₁))
        (Scheme.Modules.xFac (pullback.snd p q) (m₁ ≫ m₂) (b₁ ≫ b₂)
          (Scheme.Modules.h₁₂_eq _ m₁ m₂ b₁ b₂ hG₁ hG₂) G
          ((Scheme.Modules.pullbackComp b₁ b₂).inv.app G ≫ (Scheme.Modules.pullback b₁).map ψG₂ ≫ ψG₁)) := by
    rw [tmap_comp, tmap_comp, Scheme.Modules.xFac_comp, Scheme.Modules.xFac_comp]
  have n' : (Scheme.Modules.pullback m₁).map (tmap p q (Scheme.Modules.xFac (pullback.fst p q) m₂ a₂ hF₂ F ψF₂) (Scheme.Modules.xFac (pullback.snd p q) m₂ b₂ hG₂ G ψG₂)) ≫
        (schemePullbackTensorIso m₁ ((Scheme.Modules.pullback (pullback.fst p q)).obj F) ((Scheme.Modules.pullback (pullback.snd p q)).obj G)).hom =
      (schemePullbackTensorIso m₁ ((Scheme.Modules.pullback m₂).obj ((Scheme.Modules.pullback (pullback.fst p q)).obj F))
          ((Scheme.Modules.pullback m₂).obj ((Scheme.Modules.pullback (pullback.snd p q)).obj G))).hom ≫
        tmap p q ((Scheme.Modules.pullback m₁).map (Scheme.Modules.xFac (pullback.fst p q) m₂ a₂ hF₂ F ψF₂)) ((Scheme.Modules.pullback m₁).map (Scheme.Modules.xFac (pullback.snd p q) m₂ b₂ hG₂ G ψG₂)) := n
  have c'' : ((Scheme.Modules.pullback m₁).map (schemePullbackTensorIso m₂ ((Scheme.Modules.pullback (pullback.fst p q)).obj F) ((Scheme.Modules.pullback (pullback.snd p q)).obj G)).hom ≫
        (schemePullbackTensorIso m₁ ((Scheme.Modules.pullback m₂).obj ((Scheme.Modules.pullback (pullback.fst p q)).obj F))
          ((Scheme.Modules.pullback m₂).obj ((Scheme.Modules.pullback (pullback.snd p q)).obj G))).hom) ≫
        tmap p q ((Scheme.Modules.pullbackComp m₁ m₂).hom.app ((Scheme.Modules.pullback (pullback.fst p q)).obj F))
          ((Scheme.Modules.pullbackComp m₁ m₂).hom.app ((Scheme.Modules.pullback (pullback.snd p q)).obj G)) =
      (Scheme.Modules.pullbackComp m₁ m₂).hom.app (externalTensorProduct p q F G) ≫
        (schemePullbackTensorIso (m₁ ≫ m₂) ((Scheme.Modules.pullback (pullback.fst p q)).obj F) ((Scheme.Modules.pullback (pullback.snd p q)).obj G)).hom := c
  exact comp_shape
    (pinv := (Scheme.Modules.pullbackComp m₁ m₂).inv.app (externalTensorProduct p q F G))
    (pc := (Scheme.Modules.pullbackComp m₁ m₂).hom.app (externalTensorProduct p q F G))
    (hpc := Iso.inv_hom_id_app _ _)
    (A := (Scheme.Modules.pullback m₁).map (schemePullbackTensorIso m₂ ((Scheme.Modules.pullback (pullback.fst p q)).obj F) ((Scheme.Modules.pullback (pullback.snd p q)).obj G)).hom)
    (Tm := (Scheme.Modules.pullback m₁).map (tmap p q (Scheme.Modules.xFac (pullback.fst p q) m₂ a₂ hF₂ F ψF₂) (Scheme.Modules.xFac (pullback.snd p q) m₂ b₂ hG₂ G ψG₂)))
    (Am := (Scheme.Modules.pullback m₁).map (prodHom p q F G m₂ a₂ b₂ hF₂ hG₂ ψF₂ ψG₂))
    (hAm := Functor.map_comp _ _ _)
    (B := (schemePullbackTensorIso m₁ ((Scheme.Modules.pullback (pullback.fst p q)).obj F) ((Scheme.Modules.pullback (pullback.snd p q)).obj G)).hom)
    (T1 := tmap p q (Scheme.Modules.xFac (pullback.fst p q) m₁ a₁ hF₁ F ψF₁) (Scheme.Modules.xFac (pullback.snd p q) m₁ b₁ hG₁ G ψG₁))
    (B' := (schemePullbackTensorIso m₁ ((Scheme.Modules.pullback m₂).obj ((Scheme.Modules.pullback (pullback.fst p q)).obj F))
          ((Scheme.Modules.pullback m₂).obj ((Scheme.Modules.pullback (pullback.snd p q)).obj G))).hom)
    (Tx := tmap p q ((Scheme.Modules.pullback m₁).map (Scheme.Modules.xFac (pullback.fst p q) m₂ a₂ hF₂ F ψF₂)) ((Scheme.Modules.pullback m₁).map (Scheme.Modules.xFac (pullback.snd p q) m₂ b₂ hG₂ G ψG₂)))
    (n := n')
    (Tpc := tmap p q ((Scheme.Modules.pullbackComp m₁ m₂).hom.app ((Scheme.Modules.pullback (pullback.fst p q)).obj F))
          ((Scheme.Modules.pullbackComp m₁ m₂).hom.app ((Scheme.Modules.pullback (pullback.snd p q)).obj G)))
    (Tpci := tmap p q ((Scheme.Modules.pullbackComp m₁ m₂).inv.app ((Scheme.Modules.pullback (pullback.fst p q)).obj F))
          ((Scheme.Modules.pullbackComp m₁ m₂).inv.app ((Scheme.Modules.pullback (pullback.snd p q)).obj G)))
    (hT := hid)
    (P12 := (schemePullbackTensorIso (m₁ ≫ m₂) ((Scheme.Modules.pullback (pullback.fst p q)).obj F) ((Scheme.Modules.pullback (pullback.snd p q)).obj G)).hom)
    (c := c'') (hx := hx)

end RamanujanWeil.B6

#print axioms RamanujanWeil.B6.prodHom_comp
