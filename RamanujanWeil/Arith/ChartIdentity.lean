import RamanujanWeil.Arith.ChartValues
import RamanujanWeil.Arith.ChartSpecClassGroup

/-!
# Identity principle on `Spec R` for a Dedekind domain `R` (bridge B2, part 6)

* `isDVR_stalk`: the stalk at a nonzero prime is a discrete valuation ring;
* `ord_gl_eq_zero`: a global function not in `𝔭_x` has order `0` at `x`;
* `finite_ord_ne_zero`: a nonzero rational function has nonzero order at finitely many
  closed points;
* `eq_of_hasValAt_infinite'`: two rational functions with the same values at infinitely many
  closed points are equal.
-/

universe u

open AlgebraicGeometry CategoryTheory IsDedekindDomain Order

namespace RamanujanWeil.ChartOrder

variable {R : Type u} [CommRing R] [IsDedekindDomain R] [Nonempty (⊤ : (Spec (.of R)).Opens)]

/-- The stalk at a nonzero prime is a DVR. -/
lemma isDVR_stalk (x : Spec (.of R)) (hx : x.asIdeal ≠ ⊥) :
    IsDiscreteValuationRing ((Spec (.of R)).presheaf.stalk x) := by
  have : x.asIdeal.IsPrime := x.2
  have : IsDiscreteValuationRing (Localization.AtPrime x.asIdeal) :=
    isDVR_localization (toHeightOne x hx)
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (Spec.stalkIso (.of R) x).commRingCatIsoToRingEquiv.symm

lemma gl_ne_zero {a : R} (ha : a ≠ 0) : gl a ≠ 0 :=
  fun h0 => ha (gl_injective (h0.trans (by simp [gl])))

/-- A global function outside `𝔭_x` has order `0` at `x`. -/
lemma ord_gl_eq_zero (x : Spec (.of R)) (hx : x.asIdeal ≠ ⊥) (a : R) (ha : a ∉ x.asIdeal) :
    (Spec (.of R)).ord (gl a) x = 0 := by
  have hcoh := ChartClassGroup.coheight_eq_one x hx
  have ha0 : a ≠ 0 := fun h => ha (h ▸ x.asIdeal.zero_mem)
  rw [Scheme.ord_eq_iff hcoh (gl_ne_zero ha0), ordHom_spec_global x hx hcoh a ha0,
    ((toHeightOne x hx).intValuation_eq_one_iff_mem_primeCompl a).2 ha]
  simp

/-- **Finitely many zeros and poles.** -/
theorem finite_ord_ne_zero {h : (Spec (.of R)).functionField} (hh : h ≠ 0) :
    {x : Spec (.of R) | x.asIdeal ≠ ⊥ ∧ (Spec (.of R)).ord h x ≠ 0}.Finite := by
  let _ : Algebra R (Spec (.of R)).functionField :=
    AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec (CommRingCat.of R)
  have : IsFractionRing R (Spec (.of R)).functionField :=
    AlgebraicGeometry.functionField_isFractionRing_of_affine (CommRingCat.of R)
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) h
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hh
    rw [map_zero, zero_div]
  have hga := gl_ne_zero ha0
  have hgb := gl_ne_zero hb0
  have e : algebraMap R (Spec (.of R)).functionField a /
      algebraMap R (Spec (.of R)).functionField b = gl a * (gl b)⁻¹ := by
    rw [div_eq_mul_inv]
    rfl
  refine ((Ideal.finite_factors (I := Ideal.span {a * b}) ?_).image
    (fun v : HeightOneSpectrum R =>
      (show Spec (.of R) from (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum R)))).subset ?_
  · rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact mul_ne_zero ha0 hb0
  rintro x ⟨hx, hord⟩
  refine ⟨toHeightOne x hx, ?_, rfl⟩
  show (toHeightOne x hx).asIdeal ∣ _
  rw [Ideal.dvd_span_singleton]
  by_contra hab
  apply hord
  have ha' : a ∉ x.asIdeal := fun h => hab (Ideal.mul_mem_right _ _ h)
  have hb' : b ∉ x.asIdeal := fun h => hab (Ideal.mul_mem_left _ _ h)
  rw [e, Scheme.ord_mul hga (inv_ne_zero hgb), ord_gl_eq_zero x hx a ha', zero_add]
  have := Scheme.ord_mul (x := x) hgb (inv_ne_zero hgb)
  rw [mul_inv_cancel₀ hgb, Stacks.BombieriStepanov.scheme_ord_one,
    ord_gl_eq_zero x hx b hb'] at this
  omega

/-- **Identity principle on `Spec R`.** -/
theorem eq_of_hasValAt_infinite' {S : Set (Spec (.of R))} (hS : S.Infinite)
    (hS0 : ∀ x ∈ S, x.asIdeal ≠ ⊥) {f g : (Spec (.of R)).functionField}
    (c : Spec (.of R) → (Spec (.of R)).functionField)
    (hf : ∀ x ∈ S, ValGeo.HasValAt x f (c x)) (hg : ∀ x ∈ S, ValGeo.HasValAt x g (c x)) :
    f = g :=
  ValGeo.eq_of_hasValAt_infinite hS (fun x hx => isDVR_stalk x (hS0 x hx))
    (fun _ hh => (finite_ord_ne_zero hh).subset fun x hx => ⟨hS0 x hx.1, hx.2⟩) c hf hg

end RamanujanWeil.ChartOrder
