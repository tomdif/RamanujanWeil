import RamanujanWeil.Arith.TAlbR4_A6
import RamanujanWeil.Arith.TAlbR4_A8

/-!
# Leaf A7 (ThetaAlbanese): the homomorphism `φ_B : B ⟶ J` and `IsMonHom φ_B`

`φ_B = (siteOverIso B).inv ≫ classifyingMap Bs Λ`, `Λ = B_Q(u ∘ pr_X, pr_B)` the Mumford class
(A5), whose degree-zero property is A6 (connectedness of `B` derived from `IsAbelianVariety`).

For a test point `x : T ⟶ B`, `x ≫ φ_B` is the classifying map of `B_Q(u ∘ pr_X, x ∘ pr_T)`
(`comp_phiB`, via `classifyingMap_comp` and `picardMap_mumfordClass`). The theorem of the cube
(`classQ_cube'`, from A8's file) makes `B_Q` additive in its second slot, so
`(x * y) ≫ φ_B = (x ≫ φ_B) * (y ≫ φ_B)` (`classifyingMap_add`). Applied to `T = B ×_k B`
(proper, hence a site object) this is `μ ≫ φ_B = (φ_B ⊗ φ_B) ≫ μ`; the unit then follows by
cancellation in the group `Hom(𝟙, J)`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.TAlbR5

open Stacks.PicardFunctor RamanujanWeil.Arith.TAlb2 RamanujanWeil.Arith.TAlbR3
  RamanujanWeil.Arith.TAlbR4

/-- An abelian variety over a field is (pre)connected. -/
theorem preconnectedSpace_of_isAbelianVariety {k : Type u} [Field k] (B : Over (Spec (.of k)))
    [GrpObj B] [IsAbelianVariety k B] : PreconnectedSpace B.left := by
  have : IrreducibleSpace B.left := GeometricallyIrreducible.irreducibleSpace_of_subsingleton B.hom
  exact ⟨(IrreducibleSpace.isIrreducible_univ B.left).isConnected.isPreconnected⟩

variable {k : Type u} [Field k] (S : BigFppfSite.{u}) {X : Scheme.{u}} (hX : S.Contains X)
  (hk : S.Contains (Spec (.of k))) (f : S.obj hX ⟶ S.obj hk)
  [IsCurve k (S.inclusion.map f)] [GeometricallyIrreducible (S.inclusion.map f)]
  [Smooth (S.inclusion.map f)] [IsProper (S.inclusion.map f)]
  [IsProjectiveVariety k (S.inclusion.map f)]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ S.inclusion.map f = 𝟙 _)
  [(picardFunctor S hX hk f).IsRepresentable]
  (B : Over (Spec (.of k))) [GrpObj B] [IsCommMonObj B] [IsAbelianVariety k B]
  (L₀ : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
  (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)
  (uB : curveOver S hX hk f ⟶ B)

/-- The Mumford class of an abelian variety has degree-zero fibres (A6 with connectedness
derived from `IsAbelianVariety`). -/
theorem hasDegreeZero_mumfordClass_av :
    HasDegreeZero S hX hk f σ hσ (siteOver S hk B) (mumfordClass S hX hk f B L₀ hL uB) := by
  have := preconnectedSpace_of_isAbelianVariety B
  exact hasDegreeZero_mumfordClass S hX hk f σ hσ B L₀ hL uB

/-- **Leaf A7 (`phiB`)**: `B ≅ Bs ⟶ J`, the classifying map of the Mumford class. -/
def phiB : B ⟶ (jacobianGrp S hX hk f σ hσ).X :=
  (siteOverIso S hk B).inv ≫
    classifyingMap S hX hk f σ hσ (siteOver S hk B) (mumfordClass S hX hk f B L₀ hL uB)
      (hasDegreeZero_mumfordClass_av S hX hk f σ hσ B L₀ hL uB)

/-! ### Pulling `φ_B` back along a point `x : T ⟶ B` -/

/-- Two classifying maps of equal classes agree. -/
theorem classifyingMap_congr {T : BigFppfOver S (Spec (.of k)) hk} {a b : picardAt S hX hk f T}
    (h : a = b) (ha : HasDegreeZero S hX hk f σ hσ T a) (hb : HasDegreeZero S hX hk f σ hσ T b) :
    classifyingMap S hX hk f σ hσ T a ha = classifyingMap S hX hk f σ hσ T b hb := by
  subst h; rfl

/-- The class `B_Q(u ∘ pr_X, x ∘ pr_T)` on `X ×_k T` of a point `x : T ⟶ B`. -/
abbrev lam (T : BigFppfOver S (Spec (.of k)) hk)
    (x : (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B) : picardAt S hX hk f T :=
  Stacks.QuadraticMap.cubeBilin (classQ B L₀ hL)
    (Additive.ofMul (fst (curveOver S hX hk f)
      ((Over.post (X := S.obj hk) S.inclusion).obj T) ≫ uB))
    (Additive.ofMul (snd (curveOver S hX hk f)
      ((Over.post (X := S.obj hk) S.inclusion).obj T) ≫ x))

/-- The site morphism `T ⟶ Bs` underlying `x : T ⟶ B`. -/
def pre (T : BigFppfOver S (Spec (.of k)) hk)
    (x : (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B) : T ⟶ siteOver S hk B :=
  (fullyFaithful_overPost_bigFppfInclusion S (Spec (.of k)) hk).preimage
    (x ≫ (siteOverIso S hk B).inv)

theorem post_map_pre (T : BigFppfOver S (Spec (.of k)) hk)
    (x : (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B) :
    (Over.post (X := S.obj hk) S.inclusion).map (pre S hk B T x) =
      x ≫ (siteOverIso S hk B).inv :=
  Functor.FullyFaithful.map_preimage _ _

theorem picardMap_pre (T : BigFppfOver S (Spec (.of k)) hk)
    (x : (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B) :
    picardMap S hX hk f (pre S hk B T x) (mumfordClass S hX hk f B L₀ hL uB) =
      lam S hX hk f B L₀ hL uB T x := by
  rw [picardMap_mumfordClass, post_map_pre, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

theorem hasDegreeZero_lam (T : BigFppfOver S (Spec (.of k)) hk)
    (x : (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B) :
    HasDegreeZero S hX hk f σ hσ T (lam S hX hk f B L₀ hL uB T x) := by
  rw [← picardMap_pre]
  exact hasDegreeZero_picardMap S hX hk f σ hσ _
    (hasDegreeZero_mumfordClass_av S hX hk f σ hσ B L₀ hL uB)

/-- `x ≫ φ_B` is the classifying map of `B_Q(u ∘ pr_X, x ∘ pr_T)`. -/
theorem comp_phiB (T : BigFppfOver S (Spec (.of k)) hk)
    (x : (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B) :
    x ≫ phiB S hX hk f σ hσ B L₀ hL uB =
      classifyingMap S hX hk f σ hσ T (lam S hX hk f B L₀ hL uB T x)
        (hasDegreeZero_lam S hX hk f σ hσ B L₀ hL uB T x) := by
  have h := classifyingMap_comp S hX hk f σ hσ (pre S hk B T x)
    (mumfordClass S hX hk f B L₀ hL uB) (hasDegreeZero_mumfordClass_av S hX hk f σ hσ B L₀ hL uB)
  rw [post_map_pre, Category.assoc] at h
  exact h.trans (classifyingMap_congr S hX hk f σ hσ (picardMap_pre S hX hk f B L₀ hL uB T x) _ _)

/-- Theorem of the cube: `B_Q(u ∘ pr_X, -)` is additive. -/
theorem lam_mul (T : BigFppfOver S (Spec (.of k)) hk)
    (x y : (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B) :
    lam S hX hk f B L₀ hL uB T (x * y) =
      lam S hX hk f B L₀ hL uB T x + lam S hX hk f B L₀ hL uB T y := by
  rw [lam, MonObj.comp_mul]
  exact Stacks.QuadraticMap.cubeBilin_add_right (fun a b c => classQ_cube' B L₀ hL a b c) _ _ _

/-- `φ_B` is multiplicative on `T`-points. -/
theorem mul_comp_phiB (T : BigFppfOver S (Spec (.of k)) hk)
    (x y : (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B) :
    (x * y) ≫ phiB S hX hk f σ hσ B L₀ hL uB =
      (x ≫ phiB S hX hk f σ hσ B L₀ hL uB) * (y ≫ phiB S hX hk f σ hσ B L₀ hL uB) := by
  rw [comp_phiB, comp_phiB, comp_phiB, ← classifyingMap_add]
  exact classifyingMap_congr S hX hk f σ hσ (lam_mul S hX hk f B L₀ hL uB T x y) _ _

/-! ### `φ_B` is a homomorphism -/

instance isProper_tensor_hom : IsProper (B ⊗ B).hom := by
  rw [Over.tensorObj_hom]
  infer_instance

theorem phiB_mul_hom :
    μ[B] ≫ phiB S hX hk f σ hσ B L₀ hL uB =
      (phiB S hX hk f σ hσ B L₀ hL uB ⊗ₘ phiB S hX hk f σ hσ B L₀ hL uB) ≫
        μ[(jacobianGrp S hX hk f σ hσ).X] := by
  rw [← cancel_epi (siteOverIso S hk (B ⊗ B)).hom]
  have h1 : (siteOverIso S hk (B ⊗ B)).hom ≫ μ[B] =
      ((siteOverIso S hk (B ⊗ B)).hom ≫ fst B B) * ((siteOverIso S hk (B ⊗ B)).hom ≫ snd B B) := by
    rw [MonObj.mul_eq_mul, MonObj.comp_mul]
  rw [← Category.assoc, h1, mul_comp_phiB, Hom.mul_def, ← Category.assoc]
  congr 1

theorem one_comp_phiB :
    (1 : 𝟙_ (Over (Spec (.of k))) ⟶ B) ≫ phiB S hX hk f σ hσ B L₀ hL uB = 1 := by
  have h : ((1 : 𝟙_ (Over (Spec (.of k))) ⟶ B) ≫ phiB S hX hk f σ hσ B L₀ hL uB) * ((1 : 𝟙_ (Over (Spec (.of k))) ⟶ B) ≫ phiB S hX hk f σ hσ B L₀ hL uB) =
      (1 : 𝟙_ (Over (Spec (.of k))) ⟶ B) ≫ phiB S hX hk f σ hσ B L₀ hL uB := by
    conv_rhs => rw [← mul_one (1 : 𝟙_ (Over (Spec (.of k))) ⟶ B)]
    rw [Hom.mul_def, Hom.mul_def, Category.assoc, phiB_mul_hom, ← Category.assoc]
    congr 1
    ext <;> simp
  exact mul_eq_left.mp h

/-- **Leaf A7 (`isMonHom_phiB`).** -/
instance isMonHom_phiB : IsMonHom (phiB S hX hk f σ hσ B L₀ hL uB) where
  one_hom := by
    rw [MonObj.one_eq_one, MonObj.one_eq_one, one_comp_phiB]
  mul_hom := phiB_mul_hom S hX hk f σ hσ B L₀ hL uB

end RamanujanWeil.Arith.TAlbR5
