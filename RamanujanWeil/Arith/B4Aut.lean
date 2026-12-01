import RamanujanWeil.Arith.B4Line
import StacksFrontier.AlgebraicGeometry.Chow.RationalFunctions.OpenImmersion

/-!
# Riemann–Roch spaces under automorphisms (bridge B4, part 7)

For an automorphism `τ` of a smooth proper curve `C` over `Ω`:
* `τ` permutes the closed points (`ptEquiv`), and `ord_x(τ^♯ u) = ord_{τ x}(u)`;
* `u ∈ L(D) ↔ τ^♯ u ∈ L(D ∘ τ)` (`mem_rrSpace_pullDiv_iff`);
* **theta divisors** (`pullDiv_eq_of_preserves`): in genus one, if `u ↦ f · τ^♯ u` maps `L(D)`
  bijectively onto itself with `deg D ≥ 2`, then `D ∘ τ = D + div f`.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace RamanujanWeil.B4

open Stacks.Zeta

instance isDominant_of_isIso {X Y : Scheme.{u}} (τ : X ⟶ Y) [IsIso τ] : IsDominant τ :=
  ⟨fun y => subset_closure ⟨(inv τ).base y, by
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl⟩⟩

lemma isClosed_image {X Y : Scheme.{u}} (τ : X ⟶ Y) [IsIso τ] {x : X}
    (hx : IsClosed ({x} : Set X)) : IsClosed ({τ.base x} : Set Y) := by
  have h := hx.preimage (inv τ).base.hom.continuous
  have he : (inv τ).base ⁻¹' {x} = {τ.base x} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      rw [← h, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
    · intro h
      rw [h, ← Scheme.Hom.comp_apply, IsIso.hom_inv_id]; rfl
  rwa [he] at h

set_option linter.unusedSectionVars false

section Aut

variable {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] (τ : C ⟶ C) [IsIso τ]

/-- `τ` permutes the closed points. -/
def ptEquiv : ClosedPoint C ≃ ClosedPoint C where
  toFun x := ⟨τ.base x.1, isClosed_image τ x.2⟩
  invFun x := ⟨(inv τ).base x.1, isClosed_image (inv τ) x.2⟩
  left_inv x := Subtype.ext (by
    show (inv τ).base (τ.base x.1) = x.1
    rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]; rfl)
  right_inv x := Subtype.ext (by
    show τ.base ((inv τ).base x.1) = x.1
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl)

/-- `D ∘ τ`. -/
def pullDiv (D : ClosedPoint C →₀ ℤ) : ClosedPoint C →₀ ℤ :=
  Finsupp.equivMapDomain (ptEquiv τ).symm D

@[simp] lemma pullDiv_apply (D : ClosedPoint C →₀ ℤ) (x : ClosedPoint C) :
    pullDiv τ D x = D (ptEquiv τ x) := by
  simp [pullDiv, Finsupp.equivMapDomain_apply]

lemma deg_pullDiv (D : ClosedPoint C →₀ ℤ) : deg (pullDiv τ D) = deg D := by
  simp [deg, pullDiv, Finsupp.sum_equivMapDomain]

lemma ord_dffm (u : C.functionField) (x : C) :
    C.ord (dominantFunctionFieldMap τ u) x = C.ord u (τ.base x) :=
  Stacks.Chow.ord_dominantFunctionFieldMap_of_isOpenImmersion τ u x

end Aut

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {C : Scheme.{u}} (g : C ⟶ Spec (.of Ω))
  [IsProper g] [Smooth g] [IsCurve Ω g] [IsLocallyNoetherian C]
  (τ : C ⟶ C) [IsIso τ]

/-- **`u ∈ L(D) ↔ τ^♯ u ∈ L(D ∘ τ)`.** -/
theorem mem_rrSpace_pullDiv_iff (D : ClosedPoint C →₀ ℤ) (u : C.functionField) :
    letI := ffAlg g
    u ∈ rrSpace g D ↔ dominantFunctionFieldMap τ u ∈ rrSpace g (pullDiv τ D) := by
  letI := ffAlg g
  rw [mem_rrSpace, mem_rrSpace, map_eq_zero_iff _ (dominantFunctionFieldMap τ).injective]
  by_cases hu : u = 0
  · simp only [hu, true_or]
  simp only [hu, false_or]
  constructor
  · intro h x
    rw [pullDiv_apply, ord_dffm]
    exact h (ptEquiv τ x)
  · intro h y
    have := h ((ptEquiv τ).symm y)
    rw [pullDiv_apply, ord_dffm, Equiv.apply_symm_apply] at this
    have e : τ.base ((ptEquiv τ).symm y).1 = y.1 :=
      congrArg Subtype.val ((ptEquiv τ).apply_symm_apply y)
    rw [e] at this
    exact this

/-- **Theta divisors.** If `u ↦ f · τ^♯ u` preserves `L(D)` in both directions (genus one,
`deg D ≥ 2`), then `D ∘ τ = D + div f`. -/
theorem pullDiv_eq_of_preserves (hg : genus g = 1) {D : ClosedPoint C →₀ ℤ} (hD : 2 ≤ deg D)
    {f : C.functionField} (hf : f ≠ 0)
    (hpres : letI := ffAlg g; ∀ u, u ∈ rrSpace g D ↔ f * dominantFunctionFieldMap τ u ∈ rrSpace g D) :
    pullDiv τ D = D + divOf g hf := by
  letI := ffAlg g
  apply eq_of_rrSpace_eq g hg (by rw [deg_pullDiv]; exact hD)
    (by rw [deg, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ← deg,
      show (divOf g hf).sum (fun _ n => n) = 0 from degree_divOf g hf]; omega)
  ext w
  obtain ⟨u, rfl⟩ : ∃ u, dominantFunctionFieldMap τ u = w :=
    ⟨(Stacks.Chow.functionFieldEquiv_openImmersion τ).symm w,
      (Stacks.Chow.functionFieldEquiv_openImmersion τ).apply_symm_apply w⟩
  rw [← mem_rrSpace_pullDiv_iff, mem_rrSpace_add_divOf_iff, hpres]

end RamanujanWeil.B4
