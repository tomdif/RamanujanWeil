import RamanujanWeil.Arith.B6ProdComp

/-!
# B6 — scalar cancellation in the product descent map

If one factor of a tensor of morphisms is rescaled sectionwise by `a` and the other by `b`
with `a * b = 1`, the tensor map is unchanged. Proved at the objectwise presheaf level
(`a x ⊗ b y = (a b)(x ⊗ y)`) and transported through `sheafTensor_uncurry_map`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace RamanujanWeil.B6

variable {X Y S : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S)

lemma tmul_smul_cancel_aux {R M N : Type*} {_ : CommRing R} {_ : AddCommGroup M} {_ : Module R M}
    {_ : AddCommGroup N} {_ : Module R N} (a b : R) (h : a * b = 1) (m : M) (n : N) :
    (a • m) ⊗ₜ[R] (b • n) = m ⊗ₜ[R] n := by
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, h, one_smul]

/-- **Scalar cancellation.** -/
theorem tmap_smul_cancel {A A' B B' : (pullback p q).Modules}
    (x x' : A ⟶ A') (y y' : B ⟶ B')
    (a b : ∀ U, (pullback p q).ringCatSheaf.obj.obj U)
    (hab : ∀ U, a U * b U = 1)
    (hx : ∀ U (s : A.val.obj U), x'.val.app U s = a U • x.val.app U s)
    (hy : ∀ U (s : B.val.obj U), y'.val.app U s = b U • y.val.app U s) :
    tmap p q x' y' = tmap p q x y := by
  have key : PresheafOfModules.tensorHom
      (O := (pullback p q).presheaf) x'.val y'.val =
      PresheafOfModules.tensorHom x.val y.val := by
    refine PresheafOfModules.tensorObj_hom_ext fun U s t => ?_
    refine (PresheafOfModules.tensorHom_tmul _ _ U s t).trans
      (Eq.trans ?_ (PresheafOfModules.tensorHom_tmul _ _ U s t).symm)
    erw [hx U s, hy U t]
    exact tmul_smul_cancel_aux (a U) (b U) (hab U) _ _
  exact (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _ x' y').trans
    ((congrArg _ key).trans (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _ x y).symm)

end RamanujanWeil.B6

