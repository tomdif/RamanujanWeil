import StacksFrontier.AlgebraicGeometry.Curves.ZetaFunction.LinearSystem
import StacksFrontier.AlgebraicGeometry.Curves.ZetaFunction.PointDivisorClass

/-!
# A Riemann–Roch space of degree `≥ 2` on a genus-one curve determines its divisor
(bridge B4, part 5)

On a smooth proper curve of genus one over an algebraically closed field:
* `finrank_rrSpace_eq_deg`: `dim L(D) = deg D` when `deg D ≥ 1`;
* `exists_mem_rrSpace_ord_eq`: if `deg D ≥ 2` then for every closed point `x` some `u ∈ L(D)` has
  `ord_x u = −D(x)` (base-point freeness);
* `eq_of_rrSpace_eq`: `L(D₁) = L(D₂)` with `deg D₁, deg D₂ ≥ 2` forces `D₁ = D₂`.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace RamanujanWeil.B4

open Stacks.Zeta

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {C : Scheme.{u}} (g : C ⟶ Spec (.of Ω))
  [IsProper g] [Smooth g] [IsCurve Ω g] [IsLocallyNoetherian C]

/-- The degree of a divisor on the closed points. -/
abbrev deg (D : ClosedPoint C →₀ ℤ) : ℤ := D.sum fun _ n => n

include g in
/-- **`dim L(D) = deg D`** in genus one, for `deg D ≥ 1`. -/
theorem finrank_rrSpace_eq_deg (hg : genus g = 1) (D : ClosedPoint C →₀ ℤ) (hD : 1 ≤ deg D) :
    letI := ffAlg g
    (Module.finrank Ω (rrSpace g D) : ℤ) = deg D := by
  letI := ffAlg g
  rw [finrank_rrSpace]
  have h := h0_eq_of_le g (divisorClass g D)
    (by rw [picardDegree_divisorClass, hg]; push_cast; omega)
  rw [h, picardDegree_divisorClass, hg]
  push_cast
  ring

include g in
/-- **Base-point freeness in degree `≥ 2`.** -/
theorem exists_mem_rrSpace_ord_eq (hg : genus g = 1) (D : ClosedPoint C →₀ ℤ) (hD : 2 ≤ deg D)
    (x : ClosedPoint C) :
    letI := ffAlg g
    ∃ v ∈ rrSpace g D, v ≠ 0 ∧ C.ord v x.1 = -D x := by
  letI := ffAlg g
  classical
  set D' := D - Finsupp.single x 1
  have hdeg' : deg D' = deg D - 1 := by
    have h1 := Finsupp.sum_sub_index (f := D) (g := Finsupp.single x 1)
      (h := fun _ (n : ℤ) => n) (fun _ _ _ => rfl)
    rw [deg, deg, h1, Finsupp.sum_single_index rfl]
  have hle : rrSpace g D' ≤ rrSpace g D := by
    intro v hv
    rcases hv with h0 | hv
    · exact Or.inl h0
    refine Or.inr fun y => ?_
    have := hv y
    simp only [D', Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply] at this
    split_ifs at this <;> omega
  have hfin : FiniteDimensional Ω (rrSpace g D) :=
    FiniteDimensional.of_finrank_pos (by
      have := finrank_rrSpace_eq_deg g hg D (by omega)
      omega)
  have hlt : rrSpace g D' < rrSpace g D := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have h1 := finrank_rrSpace_eq_deg g hg D (by omega)
    have h2 := finrank_rrSpace_eq_deg g hg D' (by omega)
    rw [heq] at h2
    omega
  obtain ⟨v, hv, hv'⟩ := SetLike.exists_of_lt hlt
  have hv0 : v ≠ 0 := fun h => hv' (h ▸ Submodule.zero_mem _)
  refine ⟨v, hv, hv0, ?_⟩
  have hvD := hv.resolve_left hv0 x
  by_contra hne
  apply hv'
  refine Or.inr fun y => ?_
  have hy := hv.resolve_left hv0 y
  simp only [D', Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; omega
  · omega

include g in
/-- **`L(D)` determines `D`** in degree `≥ 2`, genus one. -/
theorem eq_of_rrSpace_eq (hg : genus g = 1) {D₁ D₂ : ClosedPoint C →₀ ℤ} (h₁ : 2 ≤ deg D₁)
    (h₂ : 2 ≤ deg D₂) (h : letI := ffAlg g; rrSpace g D₁ = rrSpace g D₂) : D₁ = D₂ := by
  letI := ffAlg g
  ext x
  obtain ⟨v₁, hv₁, hv₁0, hord₁⟩ := exists_mem_rrSpace_ord_eq g hg D₁ h₁ x
  obtain ⟨v₂, hv₂, hv₂0, hord₂⟩ := exists_mem_rrSpace_ord_eq g hg D₂ h₂ x
  have a := ((h ▸ hv₁ : v₁ ∈ rrSpace g D₂)).resolve_left hv₁0 x
  have b := ((h.symm ▸ hv₂ : v₂ ∈ rrSpace g D₁)).resolve_left hv₂0 x
  omega

end RamanujanWeil.B4

#print axioms RamanujanWeil.B4.eq_of_rrSpace_eq
