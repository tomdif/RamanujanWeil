import RamanujanWeil.Arith.TDichR2_N1
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PicardForm
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Additivity
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.TorsionDegree
import StacksFrontier.AlgebraicGeometry.PullbackInvertible.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare

/-!
# Leaf N2 — translates are numerically equivalent

Let `B` be an abelian variety over an algebraically closed field `k`, `M` an invertible
`𝒪_B`-module and `x ∈ B(k)`. Then for every family of invertible modules and every slot `j`,
replacing `M` by `t_x^*M` in slot `j` does not change the intersection number:

`(L_1 ⋯ (t_x^*M)_j ⋯ L_d · Z) = (L_1 ⋯ M_j ⋯ L_d · Z)`.

In particular `(t_x^*M · N) = (M · N)` on an abelian surface (`int_transl`).

Proof: `λ(x) = (⋯ t_x^*M ⋯) − (⋯ M ⋯)` is additive on `B(k)` by the theorem of the square
(leaf N1, `TDichR2N1.square`) and the additivity of intersection numbers in each slot
([Stacks, Tag 0BER], `intersectionNumber_tensor`). `B(k)` is divisible
(`Stacks.Groupoids.exists_pow_eq`), and an additive map from a divisible monoid to `ℤ` is zero.
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.SheafOfModules (schemeTensor)
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.TDichR3N2

open RamanujanWeil.Arith.Deuring.Geom.G7

/-! ### An additive map from a divisible monoid to `ℤ` vanishes -/

theorem map_pow_eq {G : Type*} [Monoid G] (f : G → ℤ) (hf : ∀ x y, f (x * y) = f x + f y)
    (x : G) (n : ℕ) : f (x ^ n) = n * f x := by
  have h1 : f 1 = 0 := by have := hf 1 1; simp at this; linarith
  induction n with
  | zero => simp [h1]
  | succ n ih => rw [pow_succ, hf, ih]; push_cast; ring

theorem eq_zero_of_divisible {G : Type*} [Monoid G] (f : G → ℤ)
    (hf : ∀ x y, f (x * y) = f x + f y) (hdiv : ∀ (n : ℕ), n ≠ 0 → ∀ x : G, ∃ y, y ^ n = x)
    (x : G) : f x = 0 := by
  obtain ⟨y, hy⟩ := hdiv ((f x).natAbs + 1) (by omega) x
  have h := map_pow_eq f hf y ((f x).natAbs + 1)
  rw [hy] at h
  by_contra hne
  have hy0 : f y ≠ 0 := by intro h0; rw [h0, mul_zero] at h; exact hne h
  have habs := congrArg (fun z : ℤ => |z|) h
  simp only [abs_mul, Nat.cast_add, Nat.cast_one, Int.natCast_natAbs] at habs
  rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ |f x| + 1)] at habs
  have hpos : (1 : ℤ) ≤ |f y| := Int.one_le_abs hy0
  have h3 : (|f x| + 1) * 1 ≤ (|f x| + 1) * |f y| :=
    mul_le_mul_of_nonneg_left hpos (by positivity)
  linarith

/-! ### The slot functional -/

section Slot

variable (k : Type u) [Field k] {X Z : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p]
  (i : Z ⟶ X) [IsClosedImmersion i] (d : ℕ) (hd : topologicalKrullDim Z ≤ (d : WithBot ℕ∞))
  (L : Fin d → X.Modules) [∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L q)]
  (j : Fin d)

attribute [local instance] isInvertible_update

/-- The tensor product of invertible modules is invertible (Mathlib spelling of the class). -/
theorem isInvertible_schemeTensor' (P Q : X.Modules)
    [hP : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P]
    [hQ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 Q] :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (schemeTensor X P Q) :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp
    (Stacks.SheafOfModules.isInvertible_schemeTensor X P Q
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr hP)
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr hQ))

attribute [local instance] isInvertible_schemeTensor'

/-- Slot `j` of the intersection form, with the other slots fixed to `L`. -/
def slot (P : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P] : ℤ :=
  intersectionNumber k p i d hd (Function.update L j P)

/-- Additivity of the slot functional, generic form: `T` is any module with `T ≅ P ⊗ Q`. -/
theorem slot_tensor_of_iso (T P Q : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 T]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 Q] (e : T ≅ schemeTensor X P Q) :
    slot k p i d hd L j T = slot k p i d hd L j P + slot k p i d hd L j Q :=
  intersectionNumber_tensor k p i d hd j (Function.update L j T) (Function.update L j P)
    (Function.update L j Q)
    (fun q hq => by simp [Function.update_of_ne hq])
    (fun q hq => by simp [Function.update_of_ne hq])
    (eqToIso (Function.update_self j T L) ≪≫ e ≪≫
      TDichR2N1.tensorIso (eqToIso (Function.update_self j P L)).symm
        (eqToIso (Function.update_self j Q L)).symm)

theorem slot_tensor (P Q : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 Q] :
    slot k p i d hd L j (schemeTensor X P Q) = slot k p i d hd L j P + slot k p i d hd L j Q :=
  slot_tensor_of_iso k p i d hd L j (schemeTensor X P Q) P Q (Iso.refl _)

theorem slot_iso (P Q : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 Q] (e : P ≅ Q) :
    slot k p i d hd L j P = slot k p i d hd L j Q :=
  intersectionNumber_eq_of_iso_at k p i d hd _ _ j
    (fun q hq => by simp [Function.update_of_ne hq])
    (eqToIso (by simp) ≪≫ e ≪≫ eqToIso (by simp))

end Slot

/-! ### Translates on an abelian variety over an algebraically closed field -/

section Transl

variable {k : Type u} [Field k] [IsAlgClosed k] (B : Over (Spec (.of k))) [GrpObj B]
  [AlgebraicGeometry.IsAbelianVariety k B]
  {Z : Scheme.{u}} (i : Z ⟶ B.left) [IsClosedImmersion i] (d : ℕ)
  (hd : topologicalKrullDim Z ≤ (d : WithBot ℕ∞))
  (L : Fin d → B.left.Modules)
  [∀ q, SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 (L q)]
  (j : Fin d) (M : B.left.Modules)
  [hM : SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 M]

attribute [local instance] isInvertible_update isInvertible_schemeTensor'

/-- Pullbacks of invertible modules are invertible (local instance). -/
theorem isInvertible_pullback' {X Y : Scheme.{u}} (g : X ⟶ Y) (P : Y.Modules)
    [hP : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 P] :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 ((Scheme.Modules.pullback g).obj P) :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp
    (@Stacks.Modules.isInvertible_pullback _ _ g P
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr hP))

attribute [local instance] isInvertible_pullback'

include hM in
/-- Generic form: for any family of endomorphisms `t : B(k) → End B` satisfying the theorem of
the square for `M`, the slot-`j` intersection number is invariant under `t_x^*`. -/
theorem slot_pullback_eq_of_square (t : Pt B → (B ⟶ B))
    (hsq : ∀ x y : Pt B, Nonempty (schemeTensor B.left
        ((Scheme.Modules.pullback (t (x * y)).left).obj M) M ≅
      schemeTensor B.left ((Scheme.Modules.pullback (t x).left).obj M)
        ((Scheme.Modules.pullback (t y).left).obj M)))
    (x : Pt B) :
    slot k B.hom i d hd L j ((Scheme.Modules.pullback (t x).left).obj M) =
      slot k B.hom i d hd L j M := by
  let f : Pt B → ℤ := fun x =>
    slot k B.hom i d hd L j ((Scheme.Modules.pullback (t x).left).obj M) -
      slot k B.hom i d hd L j M
  have hf : ∀ x y, f (x * y) = f x + f y := by
    intro x y
    obtain ⟨e⟩ := hsq x y
    have h := slot_iso k B.hom i d hd L j _ _ e
    rw [slot_tensor, slot_tensor] at h
    simp only [f]
    linarith
  have hdiv : ∀ (n : ℕ), n ≠ 0 → ∀ x : Pt B, ∃ y, y ^ n = x :=
    fun n hn x => Stacks.Groupoids.exists_pow_eq k B n hn x
  have := eq_zero_of_divisible f hf hdiv x
  simp only [f] at this
  linarith

include hM in
/-- **Leaf N2 (general slot, `t_y = LevelDescent.transl y : z ↦ y·z`).** -/
theorem slot_transl (x : Pt B) :
    slot k B.hom i d hd L j ((Scheme.Modules.pullback (LevelDescent.transl x).left).obj M) =
      slot k B.hom i d hd L j M :=
  slot_pullback_eq_of_square B i d hd L j M LevelDescent.transl
    (fun x y => TDichR2N1.square B M hM x y) x

include hM in
/-- **Leaf N2 (general slot, `t_b = ThetaJ.transl b : z ↦ z·b`).** -/
theorem slot_transl' (x : Pt B) :
    slot k B.hom i d hd L j ((Scheme.Modules.pullback (ThetaJ.transl x).left).obj M) =
      slot k B.hom i d hd L j M :=
  slot_pullback_eq_of_square B i d hd L j M ThetaJ.transl
    (fun x y => TDichR2N1.square' B M hM x y) x

end Transl

/-! ### The surface statement -/

section Surface

variable {k : Type u} [Field k] [IsAlgClosed k] (B : Over (Spec (.of k))) [GrpObj B]
  [AlgebraicGeometry.IsAbelianVariety k B]
  (hd : topologicalKrullDim B.left ≤ ((2 : ℕ) : WithBot ℕ∞))
  (M N : B.left.Modules)
  [hM : SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 M]
  [hN : SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 N]

/-- The two-term family `![P, Q]` of invertible modules consists of invertible modules. -/
instance isInvertible_vecTwo {X : Scheme.{u}} (P Q : X.Modules)
    [hP : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P]
    [hQ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 Q] (q : Fin 2) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (![P, Q] q) := by
  fin_cases q
  · exact hP
  · exact hQ

attribute [local instance] isInvertible_pullback' isInvertible_update

theorem vec_eq_update (P Q : B.left.Modules) : ![P, Q] = Function.update ![M, Q] 0 P := by
  funext q; fin_cases q <;> rfl

theorem vec_eq_update' (P Q : B.left.Modules) : ![Q, P] = Function.update ![Q, M] 1 P := by
  funext q; fin_cases q <;> rfl

include hM in
/-- **Leaf N2: translates are numerically equivalent.** For an abelian surface `B` over an
algebraically closed field, invertible `M`, `N` and `x ∈ B(k)`:
`(t_x^*M · N) = (M · N)`, with `t_x = LevelDescent.transl x`. -/
theorem int_transl (x : Pt B) :
    intersectionNumber k B.hom (𝟙 B.left) 2 hd
        ![(Scheme.Modules.pullback (LevelDescent.transl x).left).obj M, N] =
      intersectionNumber k B.hom (𝟙 B.left) 2 hd ![M, N] := by
  have h := slot_transl B (𝟙 B.left) 2 hd ![M, N] 0 M x
  unfold slot at h
  rw [intersectionNumber_congr_family k B.hom (𝟙 B.left) 2 hd (vec_eq_update B M _ N),
    intersectionNumber_congr_family k B.hom (𝟙 B.left) 2 hd (vec_eq_update B M M N)]
  exact h

include hN in
/-- **Leaf N2, second slot.** `(M · t_x^*N) = (M · N)`. -/
theorem int_transl_right (x : Pt B) :
    intersectionNumber k B.hom (𝟙 B.left) 2 hd
        ![M, (Scheme.Modules.pullback (LevelDescent.transl x).left).obj N] =
      intersectionNumber k B.hom (𝟙 B.left) 2 hd ![M, N] := by
  have h := slot_transl B (𝟙 B.left) 2 hd ![M, N] 1 N x
  unfold slot at h
  rw [intersectionNumber_congr_family k B.hom (𝟙 B.left) 2 hd (vec_eq_update' B N _ M),
    intersectionNumber_congr_family k B.hom (𝟙 B.left) 2 hd (vec_eq_update' B N N M)]
  exact h

include hM in
/-- **Leaf N2** for `ThetaJ.transl x : z ↦ z·x`. -/
theorem int_transl' (x : Pt B) :
    intersectionNumber k B.hom (𝟙 B.left) 2 hd
        ![(Scheme.Modules.pullback (ThetaJ.transl x).left).obj M, N] =
      intersectionNumber k B.hom (𝟙 B.left) 2 hd ![M, N] := by
  have h := slot_transl' B (𝟙 B.left) 2 hd ![M, N] 0 M x
  unfold slot at h
  rw [intersectionNumber_congr_family k B.hom (𝟙 B.left) 2 hd (vec_eq_update B M _ N),
    intersectionNumber_congr_family k B.hom (𝟙 B.left) 2 hd (vec_eq_update B M M N)]
  exact h

end Surface

end RamanujanWeil.Arith.TDichR3N2
