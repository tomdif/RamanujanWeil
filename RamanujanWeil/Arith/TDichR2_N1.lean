import StacksFrontier.AlgebraicGeometry.Cube.TheoremOfTheCube
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.ZPowPullback
import RamanujanWeil.Arith.DeuringG7LevelDescent
import RamanujanWeil.Arith.DeuringG7ThetaJ

/-!
# Leaf N1 — the theorem of the square

Let `B` be an abelian variety over a field `k`, `L` an invertible `𝒪_B`-module and `x, y ∈ B(k)`.
Then
`t_{x·y}^*L ⊗ L ≅ t_x^*L ⊗ t_y^*L`.

Proof: pull the cube relation (Stacks Tag 0BFE, `Stacks.Groupoids.pullbackPicardClass_cubeRelation`
with the theorem of the cube `Stacks.Groupoids.hasTheoremOfTheCube`) back along
`(c_x, c_y, 𝟙)` (resp. `(𝟙, c_x, c_y)`), where `c_x : B → Spec k → B` is the constant map.
Pullbacks along constant maps are trivial (`Pic (Spec k) = 0`), and we cancel in `Pic B`.

Both translation conventions of the repository are covered:
`LevelDescent.transl y = (toUnit ≫ y) * 𝟙` and `ThetaJ.transl b = 𝟙 * (toUnit ≫ b)`.
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open RingedSpaceModuleAdjunction
open Stacks.SheafOfModules (schemeTensor picardClass pullbackPicardClass)
open Stacks.Groupoids (pullbackOver isInvertible_pullbackOver)
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.TDichR2N1

open RamanujanWeil.Arith.Deuring.Geom.G7

variable {k : Type u} [Field k]

/-- The pullback class along a constant morphism `B → Spec k → A` vanishes. -/
theorem pullbackPicardClass_const {A B : Over (Spec (.of k))} (p : 𝟙_ (Over (Spec (.of k))) ⟶ A)
    (L : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
    (hL : Stacks.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf L) :
    pullbackPicardClass (toUnit B ≫ p).left L hL = 0 := by
  have hη := isInvertible_pullbackOver p L hL
  have hηtriv : Stacks.SheafOfModules.IsTrivial
      (𝟙_ (Over (Spec (.of k)))).left.presheaf (𝟙_ (Over (Spec (.of k)))).left.ringCatIsSheaf
      (pullbackOver p L) :=
    have := hη
    Stacks.PicardUFD.isTrivial_of_isInvertible_spec k _
  rw [Stacks.SheafOfModules.pullbackPicardClass_eq_zero_iff]
  exact ⟨(RingedSpaceModuleAdjunction.modulePullbackComp
      (toUnit B : B ⟶ 𝟙_ (Over (Spec (.of k)))).left.toLRSHom.toShHom
      p.left.toLRSHom.toShHom).app L ≪≫
    (modulePullback (toUnit B : B ⟶ 𝟙_ (Over (Spec (.of k)))).left.toLRSHom.toShHom).mapIso
      hηtriv.some ≪≫
    modulePullbackObjUnitIso
      (toUnit B : B ⟶ 𝟙_ (Over (Spec (.of k)))).left.toLRSHom.toShHom⟩

theorem aux₁ {G : Type*} [AddCommGroup G] {a b c d : G} (h : a + 0 + 0 + d = 0 + b + c) :
    a + d = b + c := by
  simpa using h

theorem aux₂ {G : Type*} [AddCommGroup G] {a b c d : G} (h : a + d + 0 + 0 = b + c + 0) :
    a + d = b + c := by
  simpa using h

variable (B : Over (Spec (.of k))) [GrpObj B] [IsAbelianVariety k B]
  (L : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
  (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L)

/-- **Theorem of the square, Picard-class form** (translation `z ↦ y·z`). -/
theorem picardClass_square (x y : Pt B) :
    pullbackPicardClass ((toUnit B ≫ (x * y)) * 𝟙 B).left L hL +
        picardClass B.left.presheaf B.left.ringCatIsSheaf L hL =
      pullbackPicardClass ((toUnit B ≫ x) * 𝟙 B).left L hL +
        pullbackPicardClass ((toUnit B ≫ y) * 𝟙 B).left L hL := by
  have h := Stacks.Groupoids.pullbackPicardClass_cubeRelation B
    (Stacks.Groupoids.hasTheoremOfTheCube k B) L hL (toUnit B ≫ x) (toUnit B ≫ y) (𝟙 B)
  rw [← MonObj.comp_mul, pullbackPicardClass_const, pullbackPicardClass_const,
    pullbackPicardClass_const, Over.id_left, Stacks.SheafOfModules.pullbackPicardClass_id] at h
  exact aux₁ h

/-- **Theorem of the square, Picard-class form** (translation `z ↦ z·b`). -/
theorem picardClass_square' (x y : Pt B) :
    pullbackPicardClass (𝟙 B * (toUnit B ≫ (x * y))).left L hL +
        picardClass B.left.presheaf B.left.ringCatIsSheaf L hL =
      pullbackPicardClass (𝟙 B * (toUnit B ≫ x)).left L hL +
        pullbackPicardClass (𝟙 B * (toUnit B ≫ y)).left L hL := by
  have h := Stacks.Groupoids.pullbackPicardClass_cubeRelation B
    (Stacks.Groupoids.hasTheoremOfTheCube k B) L hL (𝟙 B) (toUnit B ≫ x) (toUnit B ≫ y)
  rw [mul_assoc, ← MonObj.comp_mul, pullbackPicardClass_const, pullbackPicardClass_const,
    pullbackPicardClass_const, Over.id_left, Stacks.SheafOfModules.pullbackPicardClass_id] at h
  exact aux₂ h

include hL in
/-- **Theorem of the square** (translation `z ↦ y·z`, `ringed-space` pullback spelling). -/
theorem nonempty_square (x y : Pt B) :
    Nonempty (schemeTensor B.left (pullbackOver ((toUnit B ≫ (x * y)) * 𝟙 B) L) L ≅
      schemeTensor B.left (pullbackOver ((toUnit B ≫ x) * 𝟙 B) L)
        (pullbackOver ((toUnit B ≫ y) * 𝟙 B) L)) := by
  refine (Stacks.SheafOfModules.picardClass_eq_iff B.left.presheaf B.left.ringCatIsSheaf _ _
    (Stacks.SheafOfModules.isInvertible_schemeTensor _ _ _ (isInvertible_pullbackOver _ L hL) hL)
    (Stacks.SheafOfModules.isInvertible_schemeTensor _ _ _ (isInvertible_pullbackOver _ L hL)
      (isInvertible_pullbackOver _ L hL))).mp ?_
  rw [Stacks.SheafOfModules.picardClass_schemeTensor,
    Stacks.SheafOfModules.picardClass_schemeTensor]
  exact picardClass_square B L hL x y

include hL in
/-- **Theorem of the square** (translation `z ↦ z·b`, `ringed-space` pullback spelling). -/
theorem nonempty_square' (x y : Pt B) :
    Nonempty (schemeTensor B.left (pullbackOver (𝟙 B * (toUnit B ≫ (x * y))) L) L ≅
      schemeTensor B.left (pullbackOver (𝟙 B * (toUnit B ≫ x)) L)
        (pullbackOver (𝟙 B * (toUnit B ≫ y)) L)) := by
  refine (Stacks.SheafOfModules.picardClass_eq_iff B.left.presheaf B.left.ringCatIsSheaf _ _
    (Stacks.SheafOfModules.isInvertible_schemeTensor _ _ _ (isInvertible_pullbackOver _ L hL) hL)
    (Stacks.SheafOfModules.isInvertible_schemeTensor _ _ _ (isInvertible_pullbackOver _ L hL)
      (isInvertible_pullbackOver _ L hL))).mp ?_
  rw [Stacks.SheafOfModules.picardClass_schemeTensor,
    Stacks.SheafOfModules.picardClass_schemeTensor]
  exact picardClass_square' B L hL x y

/-- `schemeTensor` is functorial in both variables. -/
def tensorIso {X : Scheme.{u}} {M M' N N' : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)}
    (e₁ : M ≅ M') (e₂ : N ≅ N') : schemeTensor X M N ≅ schemeTensor X M' N' :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor _).mapIso e₁).app N ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor _).obj M').mapIso e₂

/-- **Theorem of the square** (leaf N1), in the repository spelling: for an invertible
`𝒪_B`-module `M` on an abelian variety `B` over a field and points `x, y ∈ B(k)`,
`t_{x·y}^*M ⊗ M ≅ t_x^*M ⊗ t_y^*M`, with `t_y = LevelDescent.transl y : z ↦ y·z`. -/
theorem square (M : B.left.Modules) (hM : Stacks.Ample.IsInvertibleModule B.left M)
    (x y : Pt B) :
    Nonempty (schemeTensor B.left
        ((Scheme.Modules.pullback (LevelDescent.transl (x * y)).left).obj M) M ≅
      schemeTensor B.left ((Scheme.Modules.pullback (LevelDescent.transl x).left).obj M)
        ((Scheme.Modules.pullback (LevelDescent.transl y).left).obj M)) := by
  have hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf M :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ M hM
  obtain ⟨e⟩ := nonempty_square B M hL x y
  exact ⟨tensorIso ((Stacks.ProjectiveBundleQuotients.pullbackIso _).app M) (Iso.refl M) ≪≫ e ≪≫
    (tensorIso ((Stacks.ProjectiveBundleQuotients.pullbackIso _).app M)
      ((Stacks.ProjectiveBundleQuotients.pullbackIso _).app M)).symm⟩

/-- **Theorem of the square** for `ThetaJ.transl b : z ↦ z·b`. -/
theorem square' (M : B.left.Modules) (hM : Stacks.Ample.IsInvertibleModule B.left M)
    (x y : Pt B) :
    Nonempty (schemeTensor B.left
        ((Scheme.Modules.pullback (ThetaJ.transl (x * y)).left).obj M) M ≅
      schemeTensor B.left ((Scheme.Modules.pullback (ThetaJ.transl x).left).obj M)
        ((Scheme.Modules.pullback (ThetaJ.transl y).left).obj M)) := by
  have hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf M :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ M hM
  obtain ⟨e⟩ := nonempty_square' B M hL x y
  exact ⟨tensorIso ((Stacks.ProjectiveBundleQuotients.pullbackIso _).app M) (Iso.refl M) ≪≫ e ≪≫
    (tensorIso ((Stacks.ProjectiveBundleQuotients.pullbackIso _).app M)
      ((Stacks.ProjectiveBundleQuotients.pullbackIso _).app M)).symm⟩

end RamanujanWeil.Arith.TDichR2N1

