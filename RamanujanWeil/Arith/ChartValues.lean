import RamanujanWeil.Arith.ChartOrderScheme
import RamanujanWeil.Arith.ValGeo

/-!
# Values of global functions on `Spec R` (bridge B2, part 3)

For a Dedekind domain `R` and a closed point `x` of `Spec R` with prime `𝔭 ≠ 0`: if
`a − b ∈ 𝔭`, then the function `a` has value `b` at `x` (`hasValAt_of_sub_mem`), by the order
formula `ord_x(a) = v_𝔭(a)` (`ChartOrder.ordHom_spec_global`).
-/

universe u

open AlgebraicGeometry CategoryTheory IsDedekindDomain Order

namespace RamanujanWeil.ChartOrder

variable {R : Type u} [CommRing R] [IsDedekindDomain R] [Nonempty (⊤ : (Spec (.of R)).Opens)]

/-- A global function of `Spec R` in its function field. -/
noncomputable abbrev gl (a : R) : (Spec (.of R)).functionField :=
  (Spec (.of R)).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R)).inv.hom a)

lemma gl_sub (a b : R) : gl a - gl b = gl (a - b) := by
  simp only [gl, map_sub]

lemma gl_injective : Function.Injective (gl (R := R)) := by
  intro a b h
  have h1 := Scheme.germToFunctionField_injective (Spec (.of R)) ⊤ h
  exact (ConcreteCategory.injective_of_mono_of_preservesPullback
    (Scheme.ΓSpecIso (.of R)).inv) h1

/-- **`a` has value `b` at `x` when `a − b ∈ 𝔭_x`.** -/
theorem hasValAt_of_sub_mem (x : Spec (.of R)) (hx : x.asIdeal ≠ ⊥) (hcoh : coheight x = 1)
    (a b : R) (h : a - b ∈ x.asIdeal) : ValGeo.HasValAt x (gl a) (gl b) := by
  by_cases hab : a - b = 0
  · left
    rw [sub_eq_zero.1 hab]
  right
  have hne : gl (a - b) ≠ 0 := fun h0 => hab (gl_injective (h0.trans (by simp [gl])))
  rw [gl_sub, Scheme.le_ord_iff hcoh hne, ordHom_spec_global x hx hcoh (a - b) hab]
  have hv := (HeightOneSpectrum.intValuation_le_pow_iff_mem (toHeightOne x hx) (a - b) 1).2
    (by rw [pow_one]; exact h)
  have hpos : 0 < (toHeightOne x hx).intValuation (a - b) :=
    zero_lt_iff.2 (HeightOneSpectrum.intValuation_ne_zero _ _ hab)
  have h1 := inv_anti₀ hpos hv
  rw [← WithZero.exp_neg, neg_neg] at h1
  exact h1

end RamanujanWeil.ChartOrder
