import RamanujanWeil.Arith.TAlbR3_A5
import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.AbelJacobi
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.ZPowPullback
import StacksFrontier.AlgebraicGeometry.Cube.TheoremOfTheCube

/-!
# Leaf A8 (ThetaAlbanese): `Λ` is invariant under constant shifts of the curve map

Let `B` be an abelian variety over `k`, `L₀` an invertible module on `B`, `Q(x) = [x^* L₀]` and
`B_Q(x, y) = Q(x + y) - Q(x) - Q(y)`. For a morphism `v : X ⟶ B`, a constant `c : 𝟙 ⟶ B`, a test
scheme `T` and `y : T ⟶ B`, the classes

`B_Q((v · c) ∘ pr_X, y ∘ pr_T)` and `B_Q(v ∘ pr_X, y ∘ pr_T)` on `X ×_k T`

differ by the pullback of the class `B_Q(c, y)` on `T` (theorem of the cube ⇒ `B_Q` additive in
the first slot), hence have the same classifying map into the Jacobian (seesaw).

* `cubeBilin_const_eq` : the difference formula (`B_Q` of the shift = original + base pullback),
  for any `Q` satisfying the cube relation.
* `classQ_cube'` : the cube relation for `classQ` on an abelian variety.
* `hasDegreeZero_cubeBilin_const_iff` : degree zero transfers.
* `classifyingMap_cubeBilin_const` : **leaf A8**.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.TAlbR4

open Stacks.PicardFunctor RamanujanWeil.Arith.TAlbR3

section Cube

variable {k : Type u} [Field k] (B : Over (Spec (.of k))) [GrpObj B]
  (L₀ : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
  (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)

/-- **The theorem of the cube** for `Q = classQ B L₀ hL` on an abelian variety `B`. -/
theorem classQ_cube' [IsAbelianVariety k B] {T : Over (Spec (.of k))}
    (x y z : Additive (T ⟶ B)) :
    classQ B L₀ hL (x + y + z) + classQ B L₀ hL x + classQ B L₀ hL y + classQ B L₀ hL z =
      classQ B L₀ hL (x + y) + classQ B L₀ hL (x + z) + classQ B L₀ hL (y + z) :=
  Stacks.Groupoids.pullbackPicardClass_cubeRelation B
    (Stacks.Groupoids.hasTheoremOfTheCube k B) L₀ hL
    (Additive.toMul x) (Additive.toMul y) (Additive.toMul z)

/-- `pr_P ≫ (v · (toUnit ≫ c)) = (pr_P ≫ v) · (pr_U ≫ toUnit ≫ c)` on `P ⊗ U`. -/
theorem fst_comp_mul_const {P U : Over (Spec (.of k))} (v : P ⟶ B) (c : 𝟙_ _ ⟶ B) :
    fst P U ≫ (v * (toUnit P ≫ c)) = (fst P U ≫ v) * (snd P U ≫ (toUnit U ≫ c)) := by
  rw [MonObj.comp_mul]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  exact Subsingleton.elim _ _

/-- **The shift formula.** If `Q` satisfies the cube relation on `P ⊗ U`, then
`B_Q((v · c) ∘ pr_P, y ∘ pr_U) = B_Q(v ∘ pr_P, y ∘ pr_U) + pr_U^* B_Q(c, y)`. -/
theorem cubeBilin_const_eq [IsCommMonObj B] {P U : Over (Spec (.of k))}
    (hQ : ∀ x y z : Additive (P ⊗ U ⟶ B),
      classQ B L₀ hL (x + y + z) + classQ B L₀ hL x + classQ B L₀ hL y + classQ B L₀ hL z =
        classQ B L₀ hL (x + y) + classQ B L₀ hL (x + z) + classQ B L₀ hL (y + z))
    (v : P ⟶ B) (c : 𝟙_ _ ⟶ B) (y : U ⟶ B) :
    Stacks.QuadraticMap.cubeBilin (classQ B L₀ hL)
        (Additive.ofMul (fst P U ≫ (v * (toUnit P ≫ c)))) (Additive.ofMul (snd P U ≫ y)) =
      Stacks.QuadraticMap.cubeBilin (classQ B L₀ hL)
        (Additive.ofMul (fst P U ≫ v)) (Additive.ofMul (snd P U ≫ y)) +
      Stacks.Picard.schemePullbackClass (snd P U).left
        (Stacks.QuadraticMap.cubeBilin (classQ B L₀ hL)
          (Additive.ofMul (toUnit U ≫ c)) (Additive.ofMul y)) := by
  rw [schemePullbackClass_cubeBilin_classQ B L₀ hL, fst_comp_mul_const B v c]
  exact Stacks.QuadraticMap.cubeBilin_add_left hQ
    (Additive.ofMul (fst P U ≫ v)) (Additive.ofMul (snd P U ≫ (toUnit U ≫ c)))
    (Additive.ofMul (snd P U ≫ y))

end Cube

section Classifying

variable {k : Type u} [Field k] (S : BigFppfSite.{u}) {X : Scheme.{u}} (hX : S.Contains X)
  (hk : S.Contains (Spec (.of k))) (f : S.obj hX ⟶ S.obj hk)
  [IsCurve k (S.inclusion.map f)] [GeometricallyIrreducible (S.inclusion.map f)]
  [Smooth (S.inclusion.map f)] [IsProper (S.inclusion.map f)]
  [IsProjectiveVariety k (S.inclusion.map f)]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ S.inclusion.map f = 𝟙 _)
  (B : Over (Spec (.of k))) [GrpObj B] [IsCommMonObj B] [IsAbelianVariety k B]
  (L₀ : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
  (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)

/-- Shorthand for the shifted class `B_Q((v · c) ∘ pr_X, y ∘ pr_T)`. -/
abbrev shiftedClass (c : 𝟙_ _ ⟶ B) (v : curveOver S hX hk f ⟶ B)
    (T : BigFppfOver S (Spec (.of k)) hk)
    (y : (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B) : picardAt S hX hk f T :=
  Stacks.QuadraticMap.cubeBilin (classQ B L₀ hL)
    (Additive.ofMul (fst (curveOver S hX hk f)
      ((Over.post (X := S.obj hk) S.inclusion).obj T) ≫ (v * (toUnit _ ≫ c))))
    (Additive.ofMul (snd (curveOver S hX hk f)
      ((Over.post (X := S.obj hk) S.inclusion).obj T) ≫ y))

/-- Shorthand for the unshifted class `B_Q(v ∘ pr_X, y ∘ pr_T)`. -/
abbrev plainClass (v : curveOver S hX hk f ⟶ B)
    (T : BigFppfOver S (Spec (.of k)) hk)
    (y : (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B) : picardAt S hX hk f T :=
  Stacks.QuadraticMap.cubeBilin (classQ B L₀ hL)
    (Additive.ofMul (fst (curveOver S hX hk f)
      ((Over.post (X := S.obj hk) S.inclusion).obj T) ≫ v))
    (Additive.ofMul (snd (curveOver S hX hk f)
      ((Over.post (X := S.obj hk) S.inclusion).obj T) ≫ y))


/-- The shifted class minus the unshifted one is pulled back from the test scheme `T`. -/
theorem sub_eq_schemePullbackClass_baseChangeProj (c : 𝟙_ _ ⟶ B)
    (v : curveOver S hX hk f ⟶ B) (T : BigFppfOver S (Spec (.of k)) hk)
    (y : (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B) :
    ∃ N : Stacks.Picard.ofScheme ((BigFppfOver.toScheme S (Spec (.of k)) hk).obj T),
      Stacks.Picard.schemePullbackClass (baseChangeProj S hX hk f T) N =
        shiftedClass S hX hk f B L₀ hL c v T y - plainClass S hX hk f B L₀ hL v T y := by
  refine ⟨Stacks.QuadraticMap.cubeBilin (classQ B L₀ hL)
    (Additive.ofMul (toUnit _ ≫ c)) (Additive.ofMul y), ?_⟩
  rw [eq_sub_iff_add_eq, add_comm]
  exact (cubeBilin_const_eq B L₀ hL (classQ_cube' B L₀ hL) v c y).symm

/-- Degree zero is insensitive to the constant shift (the difference is a base pullback, which
maps to zero in the Picard functor). -/
theorem hasDegreeZero_cubeBilin_const_iff (c : 𝟙_ _ ⟶ B) (v : curveOver S hX hk f ⟶ B)
    (T : BigFppfOver S (Spec (.of k)) hk)
    (y : (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B) :
    HasDegreeZero S hX hk f σ hσ T (shiftedClass S hX hk f B L₀ hL c v T y) ↔
      HasDegreeZero S hX hk f σ hσ T (plainClass S hX hk f B L₀ hL v T y) := by
  obtain ⟨N, hN⟩ := sub_eq_schemePullbackClass_baseChangeProj S hX hk f B L₀ hL c v T y
  have hex := exact_schemePullbackClass_baseChangeProj_toPicardFunctorHom S hX hk f σ hσ
    (isIso_baseChangeProj_c_of_isCurve S hX hk f σ hσ) T
    (Stacks.Picard.schemePullbackClass (baseChangeProj S hX hk f T) N)
  have h0 := hex.2 ⟨N, rfl⟩
  have hs : shiftedClass S hX hk f B L₀ hL c v T y =
      plainClass S hX hk f B L₀ hL v T y +
        Stacks.Picard.schemePullbackClass (baseChangeProj S hX hk f T) N := by
    rw [hN]
    exact (add_sub_cancel _ _).symm
  rw [HasDegreeZero, HasDegreeZero, hs, map_add, h0, add_zero]

/-- **Leaf A8.** `Λ` is invariant under constant shifts of the curve map: the classifying maps
of `B_Q((v · c) ∘ pr_X, y ∘ pr_T)` and `B_Q(v ∘ pr_X, y ∘ pr_T)` agree. -/
theorem classifyingMap_cubeBilin_const [(picardFunctor S hX hk f).IsRepresentable]
    (c : 𝟙_ _ ⟶ B) (v : curveOver S hX hk f ⟶ B) (T : BigFppfOver S (Spec (.of k)) hk)
    (y : (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B)
    (hx : HasDegreeZero S hX hk f σ hσ T (shiftedClass S hX hk f B L₀ hL c v T y))
    (hy : HasDegreeZero S hX hk f σ hσ T (plainClass S hX hk f B L₀ hL v T y)) :
    classifyingMap S hX hk f σ hσ T _ hx = classifyingMap S hX hk f σ hσ T _ hy :=
  (classifyingMap_eq_classifyingMap_iff S hX hk f σ hσ T hx hy).2
    (sub_eq_schemePullbackClass_baseChangeProj S hX hk f B L₀ hL c v T y)

/-- **Leaf A8**, with the degree-zero hypothesis of the unshifted class derived. -/
theorem classifyingMap_cubeBilin_const' [(picardFunctor S hX hk f).IsRepresentable]
    (c : 𝟙_ _ ⟶ B) (v : curveOver S hX hk f ⟶ B) (T : BigFppfOver S (Spec (.of k)) hk)
    (y : (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B)
    (hx : HasDegreeZero S hX hk f σ hσ T (shiftedClass S hX hk f B L₀ hL c v T y)) :
    classifyingMap S hX hk f σ hσ T _ hx =
      classifyingMap S hX hk f σ hσ T _
        ((hasDegreeZero_cubeBilin_const_iff S hX hk f σ hσ B L₀ hL c v T y).1 hx) :=
  classifyingMap_cubeBilin_const S hX hk f σ hσ B L₀ hL c v T y hx _

end Classifying

end RamanujanWeil.Arith.TAlbR4
