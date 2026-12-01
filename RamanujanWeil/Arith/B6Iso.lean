import RamanujanWeil.Arith.B6Cocycle

/-! # B6 — the product descent map of isomorphisms is an isomorphism -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace RamanujanWeil.B6

open Stacks.Tag01VSPullbackTensor

variable {X Y S : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S)

lemma tmap_id (A B : (pullback p q).Modules) : tmap p q (𝟙 A) (𝟙 B) = 𝟙 _ :=
  (Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor
    ⟨(pullback p q).toRingedSpace.presheaf, (pullback p q).toRingedSpace.IsSheaf⟩)).map_id (A, B)

instance isIso_tmap {A A' B B' : (pullback p q).Modules} (x : A ⟶ A') (y : B ⟶ B') [IsIso x]
    [IsIso y] : IsIso (tmap p q x y) :=
  ⟨⟨tmap p q (inv x) (inv y), by rw [tmap_comp, IsIso.hom_inv_id, IsIso.hom_inv_id, tmap_id],
    by rw [tmap_comp, IsIso.inv_hom_id, IsIso.inv_hom_id, tmap_id]⟩⟩

instance isIso_xFac {Z T : Scheme.{u}} (f : Z ⟶ T) (m : Z ⟶ Z) (a : T ⟶ T) (h : m ≫ f = f ≫ a)
    (F : T.Modules) (ψ : (Scheme.Modules.pullback a).obj F ⟶ F) [IsIso ψ] :
    IsIso (Scheme.Modules.xFac f m a h F ψ) := by
  unfold Scheme.Modules.xFac
  infer_instance

instance isIso_prodHom (F : X.Modules) (G : Y.Modules) (m : pullback p q ⟶ pullback p q)
    (a : X ⟶ X) (b : Y ⟶ Y) (hF : m ≫ pullback.fst p q = pullback.fst p q ≫ a)
    (hG : m ≫ pullback.snd p q = pullback.snd p q ≫ b)
    (ψF : (Scheme.Modules.pullback a).obj F ⟶ F) (ψG : (Scheme.Modules.pullback b).obj G ⟶ G)
    [IsIso ψF] [IsIso ψG] : IsIso (prodHom p q F G m a b hF hG ψF ψG) := by
  haveI := isIso_xFac (pullback.fst p q) m a hF F ψF
  haveI := isIso_xFac (pullback.snd p q) m b hG G ψG
  haveI := isIso_tmap p q (Scheme.Modules.xFac (pullback.fst p q) m a hF F ψF)
    (Scheme.Modules.xFac (pullback.snd p q) m b hG G ψG)
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) this

end RamanujanWeil.B6

