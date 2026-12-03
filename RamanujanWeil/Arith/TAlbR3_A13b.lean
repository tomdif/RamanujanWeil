import RamanujanWeil.Arith.TAlbR2_A13a
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.FunctionFieldDegree
import Mathlib.FieldTheory.Galois.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.TAlbR3A13b

section FieldTheory

variable {K L : Type*} [Field K] [Field L]

/-- **Galois step.** Let `φ : K → L` be a field extension of degree `2` and `σ` an involution of
`L` which fixes `φ(K)` and is not the identity. Then `φ(K)` is exactly the fixed field of `σ`. -/
theorem range_eq_fixed_of_finrank_eq_two (φ : K →+* L) (σ : L →+* L)
    (hσσ : ∀ x, σ (σ x) = x) (hσ : ∃ x, σ x ≠ x) (hinv : ∀ a, σ (φ a) = φ a)
    (hdeg : letI := φ.toAlgebra; Module.finrank K L = 2) :
    Set.range φ = {x | σ x = x} := by
  letI : Algebra K L := φ.toAlgebra
  have hfin : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  let τ : L ≃ₐ[K] L :=
    { toFun := σ, invFun := σ, left_inv := hσσ, right_inv := hσσ,
      map_mul' := σ.map_mul, map_add' := σ.map_add, commutes' := hinv }
  have hττ : τ * τ = 1 := AlgEquiv.ext hσσ
  have hτ1 : τ ≠ 1 := by
    obtain ⟨x, hx⟩ := hσ
    intro h
    exact hx (congrArg (fun g : L ≃ₐ[K] L => g x) h)
  let H : Subgroup (L ≃ₐ[K] L) := Subgroup.zpowers τ
  have horder : orderOf τ = 2 := orderOf_eq_prime (by rw [sq]; exact hττ) hτ1
  have hcard : Nat.card H = 2 := by
    rw [Nat.card_zpowers, horder]
  have hfixH : Module.finrank (IntermediateField.fixedField H) L = 2 := by
    rw [IntermediateField.finrank_fixedField_eq_card, hcard]
  have htower := Module.finrank_mul_finrank K (IntermediateField.fixedField H) L
  rw [hfixH, hdeg] at htower
  have h1 : Module.finrank K (IntermediateField.fixedField H) = 1 := by omega
  have hbot : IntermediateField.fixedField H = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact hinv a
  · intro hx
    have hxH : x ∈ IntermediateField.fixedField H := by
      rw [IntermediateField.mem_fixedField_iff]
      intro g hg
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      clear hg
      have hτx : τ x = x := hx
      induction n using Int.induction_on with
      | zero => rfl
      | succ n ih =>
        rw [zpow_add_one, AlgEquiv.mul_apply, hτx, ih]
      | pred n ih =>
        rw [zpow_sub_one, AlgEquiv.mul_apply]
        have : τ⁻¹ x = x := by
          conv_lhs => rw [← hτx]
          exact AlgEquiv.symm_apply_apply τ x
        rw [this, ih]
    rw [hbot, IntermediateField.mem_bot] at hxH
    obtain ⟨a, ha⟩ := hxH
    exact ⟨a, ha⟩

end FieldTheory

section Generic

variable {k : Type u} [Field k] {X A : Over (Spec (.of k))} [GrpObj A] [IsCommMonObj A]

/-- The swap `X × X ⟶ X × X`, `(x, y) ↦ (y, x)`. -/
abbrev swap (X : Over (Spec (.of k))) : X ⊗ X ⟶ X ⊗ X := lift (snd X X) (fst X X)

/-- The sum map `X × X ⟶ A`, `(x, y) ↦ a(x) · a(y)`. -/
abbrev sumMap (a : X ⟶ A) : X ⊗ X ⟶ A := (fst X X ≫ a) * (snd X X ≫ a)

theorem swap_swap (X : Over (Spec (.of k))) : swap X ≫ swap X = 𝟙 _ := by
  ext <;> simp

/-- The sum map is swap invariant (`A` commutative). -/
theorem swap_comp_sumMap (a : X ⟶ A) : swap X ≫ sumMap a = sumMap a := by
  rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, lift_fst, lift_snd, mul_comm]

end Generic

section Schemes

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-- The function-field map of the identity is the identity. -/
theorem dominantFunctionFieldMap_id :
    dominantFunctionFieldMap (𝟙 X) = RingHom.id X.functionField := by
  unfold dominantFunctionFieldMap
  simp

theorem dominantFunctionFieldMap_congr {Z W : Scheme.{u}} [IsIntegral Z] [IsIntegral W]
    {f g : Z ⟶ W} [IsDominant f] [IsDominant g] (h : f = g) :
    dominantFunctionFieldMap f = dominantFunctionFieldMap g := by
  subst h; rfl

/-- An involution `s` of `X` acts on the function field as an involution. -/
theorem dominantFunctionFieldMap_invol (s : X ⟶ X) [IsDominant s] (hss : s ≫ s = 𝟙 X)
    (x : X.functionField) :
    dominantFunctionFieldMap s (dominantFunctionFieldMap s x) = x := by
  have h := (Stacks.Chow.dominantFunctionFieldMap_comp s s).symm.trans
    ((dominantFunctionFieldMap_congr hss).trans dominantFunctionFieldMap_id)
  exact RingHom.congr_fun h x

/-- **Scheme-level Galois step (A13b core).** Let `f : X ⟶ Y` be a dominant morphism of integral
schemes, locally of finite type, of degree `deg(X/Y) = 2`, and let `s` be an involution of `X`
over `Y` (`s ≫ f = f`, `s ≫ s = 1`) acting non-trivially on `R(X)`. Then `R(Y) ⊆ R(X)` is exactly
the fixed field of `s`: `R(Y) = R(X)^{⟨s⟩}`. -/
theorem range_dominantFunctionFieldMap_eq_fixed (f : X ⟶ Y) [LocallyOfFiniteType f]
    [IsDominant f] (s : X ⟶ X) [IsDominant s] (hs : s ≫ f = f) (hss : s ≫ s = 𝟙 X)
    (hnt : ∃ x, dominantFunctionFieldMap s x ≠ x) (hdeg : degreeOver f = 2) :
    Set.range (dominantFunctionFieldMap f) = {x | dominantFunctionFieldMap s x = x} := by
  refine range_eq_fixed_of_finrank_eq_two (dominantFunctionFieldMap f)
    (dominantFunctionFieldMap s) (dominantFunctionFieldMap_invol s hss) hnt ?_ ?_
  · intro a
    have h := (Stacks.Chow.dominantFunctionFieldMap_comp s f).symm.trans
      (dominantFunctionFieldMap_congr hs)
    exact RingHom.congr_fun h a
  · let := (dominantFunctionFieldMap f).toAlgebra
    rw [← degreeOver_eq_finrank f rfl]
    exact hdeg

end Schemes

section Concrete

variable {k : Type u} [Field k] {X A : Over (Spec (.of k))} [GrpObj A] [IsCommMonObj A]

instance (X : Over (Spec (.of k))) : IsIso (swap X).left :=
  have : IsIso (swap X) := ⟨⟨swap X, swap_swap X, swap_swap X⟩⟩
  inferInstance

/-- **A13b (reduction form): `K(A) = K(X × X)^{S₂}`.** For a curve-like `X` over `k` with
`X × X` integral, a commutative group object `A` with integral underlying scheme, and
`a : X ⟶ A` whose Abel sum `σ = a ∘ pr₁ + a ∘ pr₂ : X × X ⟶ A` is dominant, locally of finite
type and of degree `2`, the image of `K(A)` in `K(X × X)` is exactly the subfield fixed by the
swap `(x, y) ↦ (y, x)`, provided the swap acts non-trivially on `K(X × X)`. -/
theorem range_sumMap_eq_swap_fixed (a : X ⟶ A) [IsIntegral (X ⊗ X).left]
    [IsIntegral A.left] [LocallyOfFiniteType (sumMap a).left] [IsDominant (sumMap a).left]
    (hnt : ∃ x, dominantFunctionFieldMap (swap X).left x ≠ x)
    (hdeg : degreeOver (sumMap a).left = 2) :
    Set.range (dominantFunctionFieldMap (sumMap a).left) =
      {x | dominantFunctionFieldMap (swap X).left x = x} :=
  range_dominantFunctionFieldMap_eq_fixed (sumMap a).left (swap X).left
    (by rw [← Over.comp_left, swap_comp_sumMap])
    (by rw [← Over.comp_left, swap_swap]; rfl) hnt hdeg

end Concrete

end RamanujanWeil.Arith.TAlbR3A13b
