import RamanujanWeil.Arith.B6Prod
import StacksFrontier.AlgebraicGeometry.ExternalTensorPullback.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.ExternalTensorProduct

/-!
# The descent isomorphism on a product from isomorphisms on the factors (bridge B6, part 2)

For schemes `X, Y` over `S`, modules `F, G`, automorphisms `a` of `X` and `b` of `Y` over `S`, and
isomorphisms `Φ_F : F|_a ≅ F`, `Φ_G : G|_b ≅ G`, there is an isomorphism
`(a ×_S b)^* (F ⊠ G) ≅ F ⊠ G` (`prodIso`), built from Stacks' pullback of an external tensor
product along a lift (`pullbackLift_externalTensorProductIso`).
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace RamanujanWeil.B6

open Stacks.Tag01VSPullbackTensor

variable {X Y S : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S) (F : X.Modules) (G : Y.Modules)
  (a : X ⟶ X) (b : Y ⟶ Y) [IsIso a] [IsIso b] (ha : a ≫ p = p) (hb : b ≫ q = q)
  (ΦF : F.restrict a ≅ F) (ΦG : G.restrict b ≅ G)

/-- `a ×_S b` as a lift. -/
abbrev prodMap : pullback p q ⟶ pullback p q :=
  pullback.lift (pullback.fst p q ≫ a) (pullback.snd p q ≫ b) (by
    rw [Category.assoc, Category.assoc, ha, hb, pullback.condition])

/-- `(f ≫ a)^* F ≅ f^* F` from `Φ_F : F|_a ≅ F`. -/
def compIso {T : Scheme.{u}} (f : T ⟶ X) :
    (Scheme.Modules.pullback (f ≫ a)).obj F ≅ (Scheme.Modules.pullback f).obj F :=
  ((Scheme.Modules.pullbackComp f a).app F).symm ≪≫
    (Scheme.Modules.pullback f).mapIso (((Scheme.Modules.restrictFunctorIsoPullback a).app F).symm ≪≫ ΦF)

/-- **The product descent isomorphism** `(a ×_S b)^* (F ⊠ G) ≅ F ⊠ G`. -/
def prodIso :
    (Scheme.Modules.pullback (prodMap p q a b ha hb)).obj (externalTensorProduct p q F G) ≅
      externalTensorProduct p q F G :=
  pullbackLift_externalTensorProductIso p q _ _ _ F G ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨(pullback p q).toRingedSpace.presheaf, (pullback p q).toRingedSpace.IsSheaf⟩).mapIso
        (compIso F a ΦF (pullback.fst p q))).app _ ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨(pullback p q).toRingedSpace.presheaf, (pullback p q).toRingedSpace.IsSheaf⟩).obj
        ((Scheme.Modules.pullback (pullback.fst p q)).obj F)).mapIso
      (compIso G b ΦG (pullback.snd p q))

end RamanujanWeil.B6
