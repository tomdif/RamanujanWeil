import RamanujanWeil.Arith.B6Scalar
import StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.IntegralTransformQcoh.Basic

/-!
# B6 — base-field scalars in the product descent map

For `A = X ×_S Y` regarded over `Spec R` (any structure map `π`), the `R`-linear structure of
Stacks (`modulesLinear`) acts sectionwise by the image of the scalar, so a tensor of morphisms
is unchanged when one factor is scaled by a unit `c` and the other by `c⁻¹`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace RamanujanWeil.B6

/-- The `R`-linear structure acts sectionwise by the image of the scalar. -/
theorem modulesLinear_smul_val_app (R : Type u) [CommRing R] (Z : Over (Spec (.of R)))
    {M N : Z.left.Modules} (c : R) (φ : M ⟶ N) (U : Z.left.Opensᵒᵖ) (s : M.val.obj U) :
    (letI := AlgebraicGeometry.modulesLinear R Z; (c • φ)).val.app U s =
      AlgebraicGeometry.baseRingToSections R Z U c • φ.val.app U s := by
  letI := AlgebraicGeometry.modulesLinear R Z
  show φ.val.app U (AlgebraicGeometry.baseRingToSections R Z U c • s) = _
  exact (φ.val.app U).hom.map_smul _ s

variable {X Y S : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S)

/-- **Unit scalars cancel across the two tensor factors.** -/
theorem tmap_smul_inv (R : Type u) [CommRing R] (π : pullback p q ⟶ Spec (.of R))
    {A A' B B' : (pullback p q).Modules} (x : A ⟶ A') (y : B ⟶ B') (c : Rˣ) :
    letI : Linear R (pullback p q).Modules := AlgebraicGeometry.modulesLinear R (Over.mk π)
    tmap p q ((c : R) • x) (((c⁻¹ : Rˣ) : R) • y) = tmap p q x y :=
  tmap_smul_cancel p q x _ y _
    (fun U => AlgebraicGeometry.baseRingToSections R (Over.mk π) U c)
    (fun U => AlgebraicGeometry.baseRingToSections R (Over.mk π) U ((c⁻¹ : Rˣ) : R))
    (fun U => by rw [← map_mul, Units.mul_inv, map_one])
    (fun U s => modulesLinear_smul_val_app R (Over.mk π) (c : R) x U s)
    (fun U s => modulesLinear_smul_val_app R (Over.mk π) _ y U s)

/-- A pulled-back scaled map is the scaled pulled-back map. -/
theorem pullback_map_smul (R : Type u) [CommRing R] {Z T : Scheme.{u}} (f : Z ⟶ T)
    (πZ : Z ⟶ Spec (.of R)) (πT : T ⟶ Spec (.of R)) (hf : f ≫ πT = πZ)
    {M N : T.Modules} (c : R) (φ : M ⟶ N) :
    letI : Linear R T.Modules := AlgebraicGeometry.modulesLinear R (Over.mk πT)
    letI : Linear R Z.Modules := AlgebraicGeometry.modulesLinear R (Over.mk πZ)
    (Scheme.Modules.pullback f).map (c • φ) = c • (Scheme.Modules.pullback f).map φ := by
  letI : Linear R T.Modules := AlgebraicGeometry.modulesLinear R (Over.mk πT)
  letI : Linear R Z.Modules := AlgebraicGeometry.modulesLinear R (Over.mk πZ)
  have hl : (Scheme.Modules.pullback f).Linear R :=
    AlgebraicGeometry.over_pullback_linear R (Over.homMk f hf : Over.mk πZ ⟶ Over.mk πT)
  exact hl.map_smul φ c

/-- The factor map is linear in `ψ`. -/
theorem xFac_smul (R : Type u) [CommRing R] {Z T : Scheme.{u}} (f : Z ⟶ T)
    (πZ : Z ⟶ Spec (.of R)) (πT : T ⟶ Spec (.of R)) (hf : f ≫ πT = πZ)
    (m : Z ⟶ Z) (a : T ⟶ T) (h : m ≫ f = f ≫ a) (F : T.Modules)
    (ψ : (Scheme.Modules.pullback a).obj F ⟶ F) (c : R) :
    letI : Linear R T.Modules := AlgebraicGeometry.modulesLinear R (Over.mk πT)
    letI : Linear R Z.Modules := AlgebraicGeometry.modulesLinear R (Over.mk πZ)
    Scheme.Modules.xFac f m a h F (c • ψ) = c • Scheme.Modules.xFac f m a h F ψ := by
  letI : Linear R T.Modules := AlgebraicGeometry.modulesLinear R (Over.mk πT)
  letI : Linear R Z.Modules := AlgebraicGeometry.modulesLinear R (Over.mk πZ)
  unfold Scheme.Modules.xFac
  rw [pullback_map_smul R f πZ πT hf]
  simp only [Linear.comp_smul]

/-- **Unit scalars cancel in the product descent map.** -/
theorem prodHom_smul_inv (R : Type u) [CommRing R] (F : X.Modules) (G : Y.Modules)
    (πX : X ⟶ Spec (.of R)) (πY : Y ⟶ Spec (.of R)) (π : pullback p q ⟶ Spec (.of R))
    (hX : pullback.fst p q ≫ πX = π) (hY : pullback.snd p q ≫ πY = π)
    (m : pullback p q ⟶ pullback p q) (a : X ⟶ X) (b : Y ⟶ Y)
    (hF : m ≫ pullback.fst p q = pullback.fst p q ≫ a)
    (hG : m ≫ pullback.snd p q = pullback.snd p q ≫ b)
    (ψF : (Scheme.Modules.pullback a).obj F ⟶ F) (ψG : (Scheme.Modules.pullback b).obj G ⟶ G)
    (c : Rˣ) :
    letI : Linear R X.Modules := AlgebraicGeometry.modulesLinear R (Over.mk πX)
    letI : Linear R Y.Modules := AlgebraicGeometry.modulesLinear R (Over.mk πY)
    prodHom p q F G m a b hF hG ((c : R) • ψF) (((c⁻¹ : Rˣ) : R) • ψG) =
      prodHom p q F G m a b hF hG ψF ψG := by
  letI : Linear R X.Modules := AlgebraicGeometry.modulesLinear R (Over.mk πX)
  letI : Linear R Y.Modules := AlgebraicGeometry.modulesLinear R (Over.mk πY)
  unfold prodHom
  rw [xFac_smul R _ π πX hX, xFac_smul R _ π πY hY]
  exact congrArg (_ ≫ ·) (tmap_smul_inv p q R π _ _ c)

end RamanujanWeil.B6


