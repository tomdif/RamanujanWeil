import RamanujanWeil.Arith.B6Lin

/-!
# C6 — the sheafified tensor product is linear over base scalars

`tmap (c • x) y = c • tmap x y` (`tmap_smul_left`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace RamanujanWeil.B6

/-- **Pointwise scalars pass through `tensorHom`** (generic ring presheaf). -/
theorem tensorHom_app_smul {C : Type*} [Category C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
    {M M' N N' : PresheafOfModules.{u} (R ⋙ forget₂ _ _)} (f f' : M ⟶ M') (g : N ⟶ N') (U : Cᵒᵖ)
    (a : (R ⋙ forget₂ CommRingCat RingCat).obj U)
    (h : ∀ s, (f'.app U).hom s = a • (f.app U).hom s)
    (z : (PresheafOfModules.tensorObj M N).obj U) :
    ((PresheafOfModules.tensorHom f' g).app U).hom z =
      a • ((PresheafOfModules.tensorHom f g).app U).hom z := by
  induction z using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans ((smul_zero a).symm.trans (congrArg _ (map_zero _).symm))
  | tmul s t =>
    erw [PresheafOfModules.tensorHom_tmul, PresheafOfModules.tensorHom_tmul]
    erw [h s]
    exact (TensorProduct.smul_tmul' _ _ _).symm
  | add z z' hz hz' => erw [map_add, map_add, hz, hz', smul_add]

variable {X Y S : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S)

/-- The tensor sheaf as an object of `(pullback p q).Modules`. -/
noncomputable abbrev TS (A B : (pullback p q).Modules) : (pullback p q).Modules :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨(pullback p q).toRingedSpace.presheaf, (pullback p q).toRingedSpace.IsSheaf⟩).obj A).obj B

theorem tmap_smul_left (R : Type u) [CommRing R] (π : pullback p q ⟶ Spec (.of R))
    {A A' B B' : (pullback p q).Modules} (x : A ⟶ A') (y : B ⟶ B') (c : R) :
    letI : Linear R (pullback p q).Modules := AlgebraicGeometry.modulesLinear R (Over.mk π)
    tmap p q (c • x) y =
      c • (show TS p q A B ⟶ TS p q A' B' from tmap p q x y) := by
  letI : Linear R (pullback p q).Modules := AlgebraicGeometry.modulesLinear R (Over.mk π)
  refine (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _ (c • x) y).trans ?_
  have e := Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map
    ⟨(pullback p q).toRingedSpace.presheaf, (pullback p q).toRingedSpace.IsSheaf⟩ x y
  change _ = c • (show TS p q A B ⟶ TS p q A' B' from
    (Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨(pullback p q).toRingedSpace.presheaf, (pullback p q).toRingedSpace.IsSheaf⟩)).map
        (X := (A, B)) (Y := (A', B')) ((x, y) : (_, _) ⟶ (_, _)))
  erw [e]
  apply ((PresheafOfModules.sheafificationAdjunction _).homEquiv _ _).injective
  erw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have hn := (PresheafOfModules.sheafificationAdjunction
    (𝟙 (Stacks.SheafOfModules.Tensor.ringSheaf
      ⟨(pullback p q).toRingedSpace.presheaf, (pullback p q).toRingedSpace.IsSheaf⟩).obj)).unit.naturality
    (PresheafOfModules.tensorHom (c • x).val y.val)
  have hn' := (PresheafOfModules.sheafificationAdjunction
    (𝟙 (Stacks.SheafOfModules.Tensor.ringSheaf
      ⟨(pullback p q).toRingedSpace.presheaf, (pullback p q).toRingedSpace.IsSheaf⟩).obj)).unit.naturality
    (PresheafOfModules.tensorHom x.val y.val)
  refine PresheafOfModules.tensorObj_hom_ext fun U s t => ?_
  have h1 := congrArg (fun φ => φ.app U (s ⊗ₜ t)) hn
  have h2 := congrArg (fun φ => φ.app U (s ⊗ₜ t)) hn'
  simp only [PresheafOfModules.comp_app, ConcreteCategory.comp_apply] at h1 h2
  have hs : ∀ (M M' : (pullback p q).Modules) (F : M ⟶ M') (z : M.val.obj U),
      (ConcreteCategory.hom (((SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars
        (𝟙 (Stacks.SheafOfModules.Tensor.ringSheaf
          ⟨(pullback p q).toRingedSpace.presheaf, (pullback p q).toRingedSpace.IsSheaf⟩).obj)).map
            (c • F)).app U)) z =
        AlgebraicGeometry.baseRingToSections R (Over.mk π) U c •
          (ConcreteCategory.hom (F.val.app U)) z :=
    fun M M' F z => modulesLinear_smul_val_app R (Over.mk π) c F U z
  have key := tensorHom_app_smul (R := (pullback p q).toRingedSpace.presheaf) x.val (c • x).val y.val U
    (AlgebraicGeometry.baseRingToSections R (Over.mk π) U c)
    (fun s => modulesLinear_smul_val_app R (Over.mk π) c x U s) (s ⊗ₜ t)
  refine h1.symm.trans ?_
  erw [PresheafOfModules.comp_app, ConcreteCategory.comp_apply]
  refine (congrArg _ key).trans ?_
  refine ((((PresheafOfModules.sheafificationAdjunction
      (𝟙 (Stacks.SheafOfModules.Tensor.ringSheaf
        ⟨(pullback p q).toRingedSpace.presheaf, (pullback p q).toRingedSpace.IsSheaf⟩).obj)).unit.app
          (A'.val.tensorObj B'.val)).app U).hom.map_smul _ _).trans ?_
  refine Eq.trans ?_ (hs (TS p q A B) (TS p q A' B')
    (show TS p q A B ⟶ TS p q A' B' from (PresheafOfModules.sheafification
      (𝟙 (Stacks.SheafOfModules.Tensor.ringSheaf
        ⟨(pullback p q).toRingedSpace.presheaf, (pullback p q).toRingedSpace.IsSheaf⟩).obj)).map
          (PresheafOfModules.tensorHom x.val y.val))
    (((PresheafOfModules.sheafificationAdjunction
      (𝟙 (Stacks.SheafOfModules.Tensor.ringSheaf
        ⟨(pullback p q).toRingedSpace.presheaf, (pullback p q).toRingedSpace.IsSheaf⟩).obj)).unit.app
          (A.val.tensorObj B.val)).app U (s ⊗ₜ t))).symm
  exact congrArg _ h2

/-- **The product descent map is linear in the first factor map.** -/
theorem prodHom_smul_left (R : Type u) [CommRing R] (F : X.Modules) (G : Y.Modules)
    (πX : X ⟶ Spec (.of R)) (π : pullback p q ⟶ Spec (.of R))
    (hX : pullback.fst p q ≫ πX = π)
    (m : pullback p q ⟶ pullback p q) (a : X ⟶ X) (b : Y ⟶ Y)
    (hF : m ≫ pullback.fst p q = pullback.fst p q ≫ a)
    (hG : m ≫ pullback.snd p q = pullback.snd p q ≫ b)
    (ψF : (Scheme.Modules.pullback a).obj F ⟶ F) (ψG : (Scheme.Modules.pullback b).obj G ⟶ G)
    (c : R) :
    letI : Linear R X.Modules := AlgebraicGeometry.modulesLinear R (Over.mk πX)
    letI : Linear R (pullback p q).Modules := AlgebraicGeometry.modulesLinear R (Over.mk π)
    prodHom p q F G m a b hF hG (c • ψF) ψG = c • prodHom p q F G m a b hF hG ψF ψG := by
  letI : Linear R X.Modules := AlgebraicGeometry.modulesLinear R (Over.mk πX)
  letI : Linear R (pullback p q).Modules := AlgebraicGeometry.modulesLinear R (Over.mk π)
  unfold prodHom
  rw [xFac_smul R _ π πX hX]
  refine (congrArg (_ ≫ ·) (tmap_smul_left p q R π _ _ c)).trans ?_
  exact Linear.comp_smul (C := (pullback p q).Modules) (R := R) _ _ _ _ c _

end RamanujanWeil.B6

