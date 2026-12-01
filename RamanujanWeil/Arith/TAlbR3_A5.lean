import RamanujanWeil.Arith.TAlb2_A3
import RamanujanWeil.Arith.TAlbR2_A4
import StacksFrontier.AlgebraicGeometry.PicardGroup.Pullback
import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.Pullback
import StacksFrontier.AlgebraicGeometry.PicardScheme.PicardFunctor
import StacksFrontier.Algebra.QuadraticMap.CubeRelation

/-!
# Leaf A5 (ThetaAlbanese): the Mumford class on `X × B` and its pullback formula

Let `B` be a commutative proper group scheme over `k` (an abelian variety), `L₀` an invertible
module on `B`, and `u : X ⟶ B` a morphism from the curve `X` of the site. With
`Q(x) = [x^* L₀]` and `B(x, y) = Q(x + y) - Q(x) - Q(y)`, the *Mumford class* is
`Λ = B(u ∘ pr_X, pr_B)` on `X ×_k B`, viewed as an element of the Picard group
`picardAt S hX hk f Bs` of the base change of `X` along the site object `Bs = siteOver S hk B`
(leaf A3), the projection `pr_B` being transported along the comparison iso `siteOverIso`.

* `mumfordClass`: the class.
* `picardMap_mumfordClass`: for `g : T ⟶ Bs`, the restriction of `Λ` along `1 × g` is
  `B(u ∘ pr_X, g ∘ pr_T)`.
* `mumfordClassA4`, `picardMap_mumfordClassA4`: the same for the pointed curve map
  `u = curveToB` of leaf A4.

This copies `polarizationClass` / `picardMap_polarizationClass`
(`CurvePicard/PolarizationSeesaw.lean`) with the Jacobian replaced by `B`. Since the Stacks modules
`CurvePicard/PolarizationSeesaw` and `Variety/Curve/CurvePowerSumMap` are not built in this
checkout, the three library inputs are restated here verbatim (same definitions, same proofs):
`classQ` (= `Stacks.CurvePower.classQ`), `schemePullbackClass_cubeBilin_classQ` and
`baseChangeMap_eq_lift`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.TAlbR3

open Stacks.PicardFunctor RamanujanWeil.Arith.TAlb2

/-! ### Library inputs (restated from unbuilt Stacks modules) -/

section Library

/-- Pulling back the class of `ψ^* L` along `φ` gives the class of `(φ ≫ ψ)^* L`
(`Stacks.CurvePower.schemePullbackClass_pullbackPicardClass`). -/
theorem schemePullbackClass_pullbackPicardClass {X Y Z : Scheme.{u}} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (L : SheafOfModules.{u} (structureSheafRing Z.toRingedSpace))
    (hL : Stacks.SheafOfModules.IsInvertible Z.presheaf Z.ringCatIsSheaf L) :
    Stacks.Picard.schemePullbackClass φ (Stacks.SheafOfModules.pullbackPicardClass ψ L hL) =
      Stacks.SheafOfModules.pullbackPicardClass (φ ≫ ψ) L hL := by
  have := hL
  rw [Stacks.SheafOfModules.pullbackPicardClass_comp φ ψ L hL
    (Stacks.RingedSpace.modulePullback_isInvertible _ L)]
  exact Stacks.Picard.pullbackClass_classOf _ _ _

theorem schemePullbackClass_sub {X Y : Scheme.{u}} (h : X ⟶ Y) (a b : Stacks.Picard.ofScheme Y) :
    Stacks.Picard.schemePullbackClass h (a - b) =
      Stacks.Picard.schemePullbackClass h a - Stacks.Picard.schemePullbackClass h b :=
  map_sub (Stacks.Picard.schemePullbackClassHom h) a b

variable {k : Type u} [Field k] (J : Over (Spec (.of k))) [GrpObj J]

/-- The class `Q(f) = [f^* N]` of a morphism into `J` (`Stacks.CurvePower.classQ`). -/
abbrev classQ (N : SheafOfModules.{u} (structureSheafRing J.left.toRingedSpace))
    (hN : Stacks.SheafOfModules.IsInvertible J.left.presheaf J.left.ringCatIsSheaf N)
    {T : Over (Spec (.of k))} (x : Additive (T ⟶ J)) :
    Stacks.SheafOfModules.PicardGroup T.left.presheaf T.left.ringCatIsSheaf :=
  Stacks.SheafOfModules.pullbackPicardClass (Additive.toMul x).left N hN

variable (N : SheafOfModules.{u} (structureSheafRing J.left.toRingedSpace))
  (hN : Stacks.SheafOfModules.IsInvertible J.left.presheaf J.left.ringCatIsSheaf N)

/-- Pulling back `Q(x)` along `h` gives `Q(h ≫ x)`. -/
theorem schemePullbackClass_classQ {X Y : Over (Spec (.of k))} (h : X ⟶ Y) (x : Additive (Y ⟶ J)) :
    Stacks.Picard.schemePullbackClass h.left (classQ J N hN x) =
      classQ J N hN (Additive.ofMul (h ≫ Additive.toMul x)) := by
  rw [classQ, schemePullbackClass_pullbackPicardClass]
  rfl

/-- Pulling back `B(x, y)` along `h` gives `B(h ≫ x, h ≫ y)`
(`Stacks.CurvePower.schemePullbackClass_cubeBilin_classQ`). -/
theorem schemePullbackClass_cubeBilin_classQ [IsCommMonObj J] {X Y : Over (Spec (.of k))}
    (h : X ⟶ Y) (x y : Additive (Y ⟶ J)) :
    Stacks.Picard.schemePullbackClass h.left
        (Stacks.QuadraticMap.cubeBilin (classQ J N hN) x y) =
      Stacks.QuadraticMap.cubeBilin (classQ J N hN) (Additive.ofMul (h ≫ Additive.toMul x))
        (Additive.ofMul (h ≫ Additive.toMul y)) := by
  simp only [Stacks.QuadraticMap.cubeBilin]
  rw [schemePullbackClass_sub, schemePullbackClass_sub, schemePullbackClass_classQ,
    schemePullbackClass_classQ, schemePullbackClass_classQ]
  congr 3
  change Additive.ofMul (h ≫ (Additive.toMul x * Additive.toMul y)) = _
  rw [MonObj.comp_mul]
  rfl

end Library

section BaseChange

variable {k : Type u} [Field k] (S : BigFppfSite.{u}) {X : Scheme.{u}} (hX : S.Contains X)
  (hk : S.Contains (Spec (.of k))) (f : S.obj hX ⟶ S.obj hk)

/-- **The base change of a morphism of test schemes** `g : T' ⟶ T` is `𝟙 × g`
(`Stacks.PicardFunctor.baseChangeMap_eq_lift`). -/
theorem baseChangeMap_eq_lift {T T' : BigFppfOver S (Spec (.of k)) hk} (g : T' ⟶ T) :
    baseChangeMap S hX hk f g =
      (lift (fst (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj T'))
        (snd _ _ ≫ (Over.post (X := S.obj hk) S.inclusion).map g) :
          curveOver S hX hk f ⊗ (Over.post (X := S.obj hk) S.inclusion).obj T' ⟶
            curveOver S hX hk f ⊗ (Over.post (X := S.obj hk) S.inclusion).obj T).left := by
  apply pullback.hom_ext
  · refine Eq.trans ?_ (congrArg Over.Hom.left (lift_fst
      (fst (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj T'))
      (snd (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj T') ≫
          (Over.post (X := S.obj hk) S.inclusion).map g))).symm
    simp only [Stacks.PicardFunctor.baseChangeMap, pullback.lift_fst, Category.comp_id]
    rfl
  · refine Eq.trans ?_ (congrArg Over.Hom.left (lift_snd
      (fst (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj T'))
      (snd (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj T') ≫
          (Over.post (X := S.obj hk) S.inclusion).map g))).symm
    simp only [Stacks.PicardFunctor.baseChangeMap, pullback.lift_snd]
    rfl

end BaseChange

section Generic

variable {k : Type u} [Field k] (S : BigFppfSite.{u}) {X : Scheme.{u}} (hX : S.Contains X)
  (hk : S.Contains (Spec (.of k))) (f : S.obj hX ⟶ S.obj hk)
  (B : Over (Spec (.of k))) [IsProper B.hom] [GrpObj B] [IsCommMonObj B]
  (L₀ : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
  (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)
  (uB : curveOver S hX hk f ⟶ B)

/-- **The Mumford class** `Λ = B(u ∘ pr_X, pr_B)` on `X ×_k B`, as a Picard class of the base
change of `X` along the site object `siteOver S hk B`. -/
abbrev mumfordClass : picardAt S hX hk f (siteOver S hk B) :=
  Stacks.QuadraticMap.cubeBilin (classQ B L₀ hL)
    (Additive.ofMul (fst (curveOver S hX hk f)
      ((Over.post (X := S.obj hk) S.inclusion).obj (siteOver S hk B)) ≫ uB))
    (Additive.ofMul (snd (curveOver S hX hk f)
      ((Over.post (X := S.obj hk) S.inclusion).obj (siteOver S hk B)) ≫ (siteOverIso S hk B).hom))

/-- **The restriction of the Mumford class** along `g : T ⟶ Bs` is `B(u ∘ pr_X, g ∘ pr_T)`. -/
theorem picardMap_mumfordClass {T : BigFppfOver S (Spec (.of k)) hk} (g : T ⟶ siteOver S hk B) :
    picardMap S hX hk f g (mumfordClass S hX hk f B L₀ hL uB) =
      Stacks.QuadraticMap.cubeBilin (classQ B L₀ hL)
        (Additive.ofMul (fst (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj T) ≫
          uB))
        (Additive.ofMul (snd (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj T) ≫
          (Over.post (X := S.obj hk) S.inclusion).map g ≫ (siteOverIso S hk B).hom)) := by
  rw [picardMap, baseChangeMap_eq_lift]
  refine (schemePullbackClass_cubeBilin_classQ B L₀ hL _ _ _).trans ?_
  congr 1
  · exact congrArg Additive.ofMul (lift_fst_assoc _ _ _)
  · exact congrArg Additive.ofMul ((lift_snd_assoc _ _ _).trans (Category.assoc _ _ _))

end Generic

section A4

open RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ RamanujanWeil.Arith.TAlbR2

variable {K : Type u} [Field K] [Fintype K]
  {B : Over (Spec (.of (AlgebraicClosure K)))} [IsProper B.hom] [GrpObj B] [IsCommMonObj B]
  (T : ThetaCurveGeom B)
  (S : BigFppfSite.{u}) (hX : S.Contains T.X)
  (hk : S.Contains (Spec (.of (AlgebraicClosure K)))) (f : S.obj hX ⟶ S.obj hk)
  (hf : S.inclusion.map f = T.incl ≫ B.hom)
  (L₀ : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
  (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)

/-- The Mumford class for the pointed curve map `u = curveToB` of leaf A4. -/
abbrev mumfordClassA4 : picardAt S hX hk f (siteOver S hk B) :=
  mumfordClass S hX hk f B L₀ hL (curveToB T S hX hk f hf)

/-- **Restriction of the A4 Mumford class** along `g : T' ⟶ Bs`. -/
theorem picardMap_mumfordClassA4 {T' : BigFppfOver S (Spec (.of (AlgebraicClosure K))) hk}
    (g : T' ⟶ siteOver S hk B) :
    picardMap S hX hk f g (mumfordClassA4 T S hX hk f hf L₀ hL) =
      Stacks.QuadraticMap.cubeBilin (classQ B L₀ hL)
        (Additive.ofMul (fst (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj T') ≫
          curveToB T S hX hk f hf))
        (Additive.ofMul (snd (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj T') ≫
          (Over.post (X := S.obj hk) S.inclusion).map g ≫ (siteOverIso S hk B).hom)) :=
  picardMap_mumfordClass S hX hk f B L₀ hL _ g

end A4

end RamanujanWeil.Arith.TAlbR3
