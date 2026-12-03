import RamanujanWeil.Arith.B4Iso
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-!
# Transport of Riemann–Roch spaces along isomorphisms of curves (bridge B8, part 1)

For an isomorphism `ι : C ⟶ C'` of integral locally Noetherian schemes:
* `ι` identifies closed points (`ptEquiv₂`), with `ord_x(ι^♯ u) = ord_{ι x}(u)`;
* for curves `C → Spec Ω`, `C' → Spec Ω`: `u ∈ L_{C'}(D') ↔ ι^♯ u ∈ L_C(D' ∘ ι)`
  (`mem_rrSpace_pullDiv₂_iff`);
* `pullDiv₂` is functorial (`pullDiv₂_comp`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace RamanujanWeil.B4

open Stacks.Zeta

section Iso

variable {C C' : Scheme.{u}} [IsIntegral C] [IsIntegral C'] [IsLocallyNoetherian C]
  [IsLocallyNoetherian C'] (ι : C ⟶ C') [IsIso ι]

/-- `ι` identifies the closed points. -/
def ptEquiv₂ : ClosedPoint C ≃ ClosedPoint C' where
  toFun x := ⟨ι.base x.1, isClosed_image ι x.2⟩
  invFun x := ⟨(inv ι).base x.1, isClosed_image (inv ι) x.2⟩
  left_inv x := Subtype.ext (by
    show (inv ι).base (ι.base x.1) = x.1
    rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]; rfl)
  right_inv x := Subtype.ext (by
    show ι.base ((inv ι).base x.1) = x.1
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl)

/-- `D' ∘ ι`. -/
def pullDiv₂ (D : ClosedPoint C' →₀ ℤ) : ClosedPoint C →₀ ℤ :=
  Finsupp.equivMapDomain (ptEquiv₂ ι).symm D

@[simp] lemma pullDiv₂_apply (D : ClosedPoint C' →₀ ℤ) (x : ClosedPoint C) :
    pullDiv₂ ι D x = D (ptEquiv₂ ι x) := by
  simp [pullDiv₂, Finsupp.equivMapDomain_apply]

lemma deg_pullDiv₂ (D : ClosedPoint C' →₀ ℤ) : deg (pullDiv₂ ι D) = deg D := by
  simp [deg, pullDiv₂, Finsupp.sum_equivMapDomain]

lemma ord_dffm₂ (u : C'.functionField) (x : C) :
    C.ord (dominantFunctionFieldMap ι u) x = C'.ord u (ι.base x) :=
  Stacks.Chow.ord_dominantFunctionFieldMap_of_isOpenImmersion ι u x

end Iso

lemma pullDiv₂_comp {C C' C'' : Scheme.{u}} [IsIntegral C] [IsIntegral C'] [IsIntegral C'']
    [IsLocallyNoetherian C] [IsLocallyNoetherian C'] [IsLocallyNoetherian C'']
    (ι : C ⟶ C') (κ : C' ⟶ C'') [IsIso ι] [IsIso κ] (D : ClosedPoint C'' →₀ ℤ) :
    pullDiv₂ (ι ≫ κ) D = pullDiv₂ ι (pullDiv₂ κ D) := by
  ext x
  simp only [pullDiv₂_apply]
  congr 1

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {C C' : Scheme.{u}}
  (g : C ⟶ Spec (.of Ω)) [IsProper g] [Smooth g] [IsCurve Ω g] [IsLocallyNoetherian C]
  (g' : C' ⟶ Spec (.of Ω)) [IsProper g'] [Smooth g'] [IsCurve Ω g'] [IsLocallyNoetherian C']
  (ι : C ⟶ C') [IsIso ι]

/-- **`u ∈ L_{C'}(D') ↔ ι^♯ u ∈ L_C(D' ∘ ι)`.** -/
theorem mem_rrSpace_pullDiv₂_iff (D : ClosedPoint C' →₀ ℤ) (u : C'.functionField) :
    (letI := ffAlg g'; u ∈ rrSpace g' D) ↔
      (letI := ffAlg g; dominantFunctionFieldMap ι u ∈ rrSpace g (pullDiv₂ ι D)) := by
  rw [mem_rrSpace, mem_rrSpace, map_eq_zero_iff _ (dominantFunctionFieldMap ι).injective]
  by_cases hu : u = 0
  · simp only [hu, true_or]
  simp only [hu, false_or]
  constructor
  · intro h x
    rw [pullDiv₂_apply, ord_dffm₂]
    exact h (ptEquiv₂ ι x)
  · intro h y
    have := h ((ptEquiv₂ ι).symm y)
    rw [pullDiv₂_apply, ord_dffm₂, Equiv.apply_symm_apply] at this
    have e : ι.base ((ptEquiv₂ ι).symm y).1 = y.1 :=
      congrArg Subtype.val ((ptEquiv₂ ι).apply_symm_apply y)
    rw [e] at this
    exact this

end RamanujanWeil.B4
