import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# Order of vanishing at a localization of a Dedekind domain

Let `R` be a Dedekind domain and `v` a height-one prime. The localization `R_v` is a discrete
valuation ring, and the order of vanishing there (`Ring.ordFrac`, which is what Mathlib's
`AlgebraicGeometry.Scheme.ord` reads off a stalk) of an element `a ∈ R` is the exponent of `v` in
the factorization of `(a)`, i.e. `v.intValuation a`.

This is item 3 of `ChartDivisorClass` (`docs/ARITH_DEURING_G7_CHARTDEDEKIND.md`), in purely
algebraic form; the scheme-theoretic transport through the stalk iso is separate.
-/

open IsLocalRing IsDedekindDomain

namespace RamanujanWeil.ChartOrder

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (v : HeightOneSpectrum R)

instance isDVR_localization : IsDiscreteValuationRing (Localization.AtPrime v.asIdeal) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R v.ne_bot _

/-- Containment in a power of `v` can be tested after localizing at `v`. -/
lemma span_le_pow_iff (a : R) (e : ℕ) :
    Ideal.span {a} ≤ v.asIdeal ^ e ↔
      Ideal.span {algebraMap R (Localization.AtPrime v.asIdeal) a} ≤
        maximalIdeal (Localization.AtPrime v.asIdeal) ^ e := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow, Ideal.span_le, Ideal.span_le,
    Set.singleton_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, SetLike.mem_coe]
  refine ⟨fun h => Ideal.mem_map_of_mem _ h, fun h => ?_⟩
  have hrad : (v.asIdeal ^ e).radical = v.asIdeal := by
    rw [Ideal.radical_pow v.asIdeal he.ne', v.isPrime.radical]
  have hprim : (v.asIdeal ^ e).IsPrimary :=
    Ideal.isPrimary_of_isMaximal_radical (by rw [hrad]; exact v.isMaximal)
  have hdis : Disjoint (v.asIdeal.primeCompl : Set R) (v.asIdeal ^ e : Ideal R) := by
    rw [Set.disjoint_left]
    intro x hx hxe
    exact hx (Ideal.pow_le_self he.ne' hxe)
  rw [← IsLocalization.under_map_of_isPrimary_disjoint v.asIdeal.primeCompl
    (Localization.AtPrime v.asIdeal) hprim hdis]
  exact h

/-- **The `v`-adic valuation of `a ∈ R` is the valuation of `a` in the DVR `R_v`.** -/
theorem intValuation_localization (a : R) (ha : a ≠ 0) :
    (IsDiscreteValuationRing.maximalIdeal (Localization.AtPrime v.asIdeal)).intValuation
        (algebraMap R (Localization.AtPrime v.asIdeal) a) = v.intValuation a := by
  set S := Localization.AtPrime v.asIdeal
  have hinj : Function.Injective (algebraMap R S) :=
    IsLocalization.injective S v.asIdeal.primeCompl_le_nonZeroDivisors
  have ha' : algebraMap R S a ≠ 0 := (map_ne_zero_iff _ hinj).2 ha
  rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ ha',
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ ha]
  congr 3
  refine multiplicity_eq_of_emultiplicity_eq (emultiplicity_eq_emultiplicity_iff.2 fun n => ?_)
  rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le]
  exact (span_le_pow_iff v a n).symm

/-- **Order of vanishing at `v` of an element of `R`**: in the DVR `R_v`, with any fraction field
`L`, `ordFrac (a) = (v.intValuation a)⁻¹`, i.e. the exponent of `v` in `(a)`. -/
theorem ordFrac_algebraMap (L : Type*) [Field L] [Algebra (Localization.AtPrime v.asIdeal) L]
    [IsFractionRing (Localization.AtPrime v.asIdeal) L] (a : R) (ha : a ≠ 0) :
    Ring.ordFrac (Localization.AtPrime v.asIdeal)
        (algebraMap (Localization.AtPrime v.asIdeal) L
          (algebraMap R (Localization.AtPrime v.asIdeal) a)) = (v.intValuation a)⁻¹ := by
  have hinj : Function.Injective (algebraMap R (Localization.AtPrime v.asIdeal)) :=
    IsLocalization.injective _ v.asIdeal.primeCompl_le_nonZeroDivisors
  rw [Ring.ordFrac_eq_intValuation ((map_ne_zero_iff _ hinj).2 ha),
    intValuation_localization v a ha]

/-- **The order of vanishing in a DVR is preserved by ring isomorphisms.** Needed to move the
order of vanishing from the stalk of `Spec R` (Mathlib's `Scheme.ord`) to `Localization.AtPrime`. -/
theorem ord_ringEquiv {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] (e : A ≃+* B) (a : A) :
    haveI := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
    Ring.ord B (e a) = Ring.ord A a := by
  haveI := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  by_cases ha : a = 0
  · subst ha
    simp
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  have hϖ' : Irreducible (e ϖ) := (MulEquiv.irreducible_iff (e : A ≃* B)).2 hϖ
  rw [Ring.ord_eq_addVal, Ring.ord_eq_addVal, IsDiscreteValuationRing.addVal_def' u hϖ n,
    map_mul, map_pow, IsDiscreteValuationRing.addVal_def (e u * e ϖ ^ n) (Units.map (e : A →* B) u) hϖ' n rfl]

end RamanujanWeil.ChartOrder
