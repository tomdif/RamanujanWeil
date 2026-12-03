import StacksFrontier.AlgebraicGeometry.BirationalDenseOpenIso.Basic
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVariety
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.AlgClosedField
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Leaf A16: a birational surjective homomorphism of abelian varieties is an isomorphism

Let `k` be algebraically closed and `φ : A ⟶ A'` a homomorphism of abelian varieties over `k`
whose underlying morphism of schemes is birational and surjective. Then `φ` is an isomorphism.

Proof. `φ` is proper, hence closed, so by Stacks Tag 0BAC (in the form
`exists_dense_open_isIso_morphismRestrict_of_isClosedMap`) there is a dense open `W ⊆ A'` over
which `φ` is an isomorphism. For a `k`-point `a` of `A`, `t_a ≫ φ = φ ≫ t_{φ a}` (translations),
so `φ` is an isomorphism over `t_{φ a}⁻¹(W)`. These opens cover `A'`: otherwise the closed set of
points missed by all of them contains a closed point `z` (Jacobson), i.e. a `k`-point; choosing a
`k`-point `w ∈ W` and lifting `w · z⁻¹` along `φ` (surjective on `k`-points) gives a translate
containing `z`. Being an isomorphism is local on the target.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace RamanujanWeil.Arith.TAlbR2A16

variable {k : Type u} [Field k]

section Translate

variable {X : Over (Spec (.of k))} [GrpObj X]

/-- Left translation by a `k`-point, `x ↦ b · x`, as an automorphism (no commutativity needed). -/
noncomputable def tr (b : 𝟙_ (Over (Spec (.of k))) ⟶ X) : X ≅ X where
  hom := (toUnit X ≫ b) * 𝟙 X
  inv := (toUnit X ≫ b⁻¹) * 𝟙 X
  hom_inv_id := by
    rw [MonObj.comp_mul, ← Category.assoc, toUnit_unique (_ ≫ toUnit X) (toUnit X),
      Category.comp_id, GrpObj.comp_inv, inv_mul_cancel_left]
  inv_hom_id := by
    rw [MonObj.comp_mul, ← Category.assoc, toUnit_unique (_ ≫ toUnit X) (toUnit X),
      Category.comp_id, GrpObj.comp_inv, mul_inv_cancel_left]

theorem comp_tr_hom {T : Over (Spec (.of k))} (b : 𝟙_ (Over (Spec (.of k))) ⟶ X) (x : T ⟶ X) :
    x ≫ (tr b).hom = (toUnit T ≫ b) * x := by
  show x ≫ ((toUnit X ≫ b) * 𝟙 X) = _
  rw [MonObj.comp_mul, ← Category.assoc, toUnit_unique (x ≫ toUnit X) (toUnit T),
    Category.comp_id]

theorem pt_comp_tr_hom (b p : 𝟙_ (Over (Spec (.of k))) ⟶ X) : p ≫ (tr b).hom = b * p := by
  rw [comp_tr_hom, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]

/-- Translations are compatible with homomorphisms: `t_a ≫ φ = φ ≫ t_{φ a}`. -/
theorem tr_comp {Y : Over (Spec (.of k))} [GrpObj Y] (φ : X ⟶ Y) [IsMonHom φ]
    (a : 𝟙_ (Over (Spec (.of k))) ⟶ X) : (tr a).hom ≫ φ = φ ≫ (tr (a ≫ φ)).hom := by
  rw [comp_tr_hom]
  show ((toUnit X ≫ a) * 𝟙 X) ≫ φ = _
  rw [MonObj.mul_comp, Category.id_comp, Category.assoc]

end Translate

/-- Equivariance transports "isomorphism over `V`" to "isomorphism over `eY⁻¹(V)`". -/
theorem isIso_morphismRestrict_of_comm {X Y : Scheme.{u}} (f : X ⟶ Y) (eX : X ⟶ X)
    (eY : Y ⟶ Y) [IsIso eX] [IsIso eY] (h : eX ≫ f = f ≫ eY) (V : Y.Opens)
    [IsIso (f ∣_ V)] : IsIso (f ∣_ eY ⁻¹ᵁ V) := by
  have i1 : IsIso (eX ∣_ f ⁻¹ᵁ V) := inferInstance
  have i2 : IsIso (eY ∣_ V) := inferInstance
  have h1 : IsIso ((eX ≫ f) ∣_ V) := by
    rw [morphismRestrict_comp]; exact IsIso.comp_isIso' i1 inferInstance
  rw [h, morphismRestrict_comp] at h1
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ i2 h1

/-- **Leaf A16.** Over an algebraically closed field, a homomorphism of abelian varieties whose
underlying morphism is birational and surjective is an isomorphism. -/
theorem isIso_of_isBirational_of_isMonHom [IsAlgClosed k] {A A' : Over (Spec (.of k))}
    [GrpObj A] [GrpObj A'] [AlgebraicGeometry.IsAbelianVariety k A]
    [AlgebraicGeometry.IsAbelianVariety k A'] (φ : A ⟶ A') [IsMonHom φ]
    (hb : IsBirational φ.left) (hs : Surjective φ.left) : IsIso φ := by
  have : Finite (irreducibleComponents A.left) := by
    rw [irreducibleComponents_eq_singleton]; infer_instance
  have : Finite (irreducibleComponents A'.left) := by
    rw [irreducibleComponents_eq_singleton]; infer_instance
  have hp : IsProper φ.left := by
    have : IsProper (φ.left ≫ A'.hom) := by rw [Over.w φ]; infer_instance
    exact IsProper.of_comp _ A'.hom
  have hcl : IsClosedMap φ.left.base :=
    MorphismProperty.universally_le (topologically @IsClosedMap) φ.left
      UniversallyClosed.universally_isClosedMap
  have hlft : LocallyOfFiniteType φ.left := inferInstance
  obtain ⟨W, hWd, hWi⟩ := exists_dense_open_isIso_morphismRestrict_of_isClosedMap φ.left hb hcl
    (Or.inl ⟨hlft, inferInstance⟩)
  have : JacobsonSpace A'.left := LocallyOfFiniteType.jacobsonSpace A'.hom
  let P : ∀ z : A'.left, IsClosed {z} → (𝟙_ (Over (Spec (.of k))) ⟶ A') := fun z hz =>
    Over.homMk (pointOfClosedPoint A'.hom z hz) (by simpa using pointOfClosedPoint_comp A'.hom z hz)
  have hP : ∀ z hz, (P z hz).left (IsLocalRing.closedPoint k) = z := fun z hz =>
    pointOfClosedPoint_apply _ _ _ _
  have cover : ∀ y : A'.left, ∃ a : 𝟙_ (Over (Spec (.of k))) ⟶ A,
      (tr (a ≫ φ)).hom.left y ∈ W := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨y, hy⟩ := hcon
    let Z : Set A'.left := ⋂ a : (𝟙_ (Over (Spec (.of k))) ⟶ A),
      (tr (a ≫ φ)).hom.left.base ⁻¹' (W : Set A'.left)ᶜ
    have hZc : IsClosed Z := isClosed_iInter fun a =>
      W.2.isClosed_compl.preimage (tr (a ≫ φ)).hom.left.continuous
    have hZne : Z.Nonempty := ⟨y, Set.mem_iInter.2 hy⟩
    obtain ⟨z, hzZ, hz₀⟩ := nonempty_inter_closedPoints hZne hZc.isLocallyClosed
    have hz : IsClosed {z} := hz₀
    have hWne : (W : Set A'.left).Nonempty := hWd.nonempty
    obtain ⟨w, hwW, hw₀⟩ := nonempty_inter_closedPoints hWne W.2.isLocallyClosed
    have hw : IsClosed {w} := hw₀
    let t := P w hw * (P z hz)⁻¹
    obtain ⟨x, hx1, hx2⟩ := exists_comp_eq_of_surjective_of_isAlgClosed A.hom A'.hom φ.left
      (Over.w φ) t.left (by simpa using Over.w t)
    let a : 𝟙_ (Over (Spec (.of k))) ⟶ A := Over.homMk x (by simpa using hx1)
    have ha : a ≫ φ = t := Over.OverMorphism.ext hx2
    apply Set.mem_iInter.1 hzZ a
    show (tr (a ≫ φ)).hom.left z ∈ W
    have htz : t * P z hz = P w hw := inv_mul_cancel_right _ _
    have e : ((P z hz ≫ (tr t).hom).left) (IsLocalRing.closedPoint k) =
        (P w hw).left (IsLocalRing.closedPoint k) :=
      congrArg (fun r => r.left (IsLocalRing.closedPoint k))
        ((pt_comp_tr_hom t (P z hz)).trans htz)
    have e2 : (tr t).hom.left ((P z hz).left (IsLocalRing.closedPoint k)) =
        (P w hw).left (IsLocalRing.closedPoint k) := e
    rw [hP z hz, hP w hw] at e2
    rw [ha, e2]
    exact hwW
  have hU : (⨆ a : (𝟙_ (Over (Spec (.of k))) ⟶ A), (tr (a ≫ φ)).hom.left ⁻¹ᵁ W) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨a, ha⟩ := cover y
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨a, ha⟩
  have hiso : MorphismProperty.isomorphisms Scheme φ.left := by
    refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top
      (P := MorphismProperty.isomorphisms Scheme) _ hU).2 fun a => ?_
    have : IsIso (tr a).hom.left := inferInstanceAs (IsIso ((Over.forget _).mapIso (tr a)).hom)
    have : IsIso (tr (a ≫ φ)).hom.left :=
      inferInstanceAs (IsIso ((Over.forget _).mapIso (tr (a ≫ φ))).hom)
    exact isIso_morphismRestrict_of_comm φ.left (tr a).hom.left (tr (a ≫ φ)).hom.left
      (by rw [← Over.comp_left, tr_comp, Over.comp_left]) W
  have : IsIso ((Over.forget _).map φ) := hiso
  exact isIso_of_reflects_iso φ (Over.forget _)

end RamanujanWeil.Arith.TAlbR2A16
