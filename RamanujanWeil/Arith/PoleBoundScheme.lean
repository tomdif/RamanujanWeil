import RamanujanWeil.Arith.PoleBound
import RamanujanWeil.Arith.ChartOrder
import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.ValuationCenter
import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.Local

/-!
# The pole bound at the points of a scheme

Let `X` be an integral locally Noetherian scheme with function field `F ⊇ Ω`, and `t ∈ F`
transcendental over `Ω` with `[F : Ω(t)]` finite. At a point `x` of codimension one with a
discrete valuation ring as local ring, containing `Ω`, where `t` has positive order, the local
ring `V_x ⊆ F` is a proper valuation subring containing `Ω` in which `t` is a nonunit, and

    ord_x(t) = multiplicity Q_{V_x} (t)        (`ord_eq_multiplicity`),

the order being read in the local ring transported to `B_{Q}` (`V_x = B_Q`,
`PoleBound.valuationSubringAtPrime_eq`).
-/

universe u

open AlgebraicGeometry IsDedekindDomain IsLocalRing Order IntermediateField
open Stacks.Adeles.GlobalFunctionField Stacks.BombieriStepanov RamanujanWeil.PoleBound

namespace RamanujanWeil.PoleBound

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  [Algebra Ω X.functionField] {t : X.functionField}
  {x : X} (hx : coheight x = 1) [IsDiscreteValuationRing (X.presheaf.stalk x)]

include hx

/-- `t` lies in the local ring when its order is nonnegative. -/
lemma mem_stalkValuationSubring_of_ord_nonneg (h : 0 ≤ X.ord t x) :
    t ∈ stalkValuationSubring x :=
  exists_algebraMap_eq_of_ord_nonneg hx h

/-- `t` is a nonunit of the local ring when its order is positive. -/
lemma mem_maximalIdeal_of_ord_pos (h : 0 < X.ord t x) :
    (⟨t, mem_stalkValuationSubring_of_ord_nonneg hx h.le⟩ : stalkValuationSubring x) ∈
      maximalIdeal (stalkValuationSubring x) := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨s, hs⟩ := exists_algebraMap_eq_of_ord_nonneg hx h.le
  have hsu : IsUnit s := by
    have hu' : IsUnit ((stalkEquivValuationSubring x).symm
        ⟨t, mem_stalkValuationSubring_of_ord_nonneg hx h.le⟩) := hu.map _
    have : (stalkEquivValuationSubring x).symm
        ⟨t, mem_stalkValuationSubring_of_ord_nonneg hx h.le⟩ = s := by
      apply (stalkEquivValuationSubring x).injective
      rw [RingEquiv.apply_symm_apply]
      exact Subtype.ext (by rw [coe_stalkEquivValuationSubring, hs])
    rwa [this] at hu'
  obtain ⟨d, hd⟩ := hsu.exists_right_inv
  have hs0 : s ≠ 0 := hsu.ne_zero
  have hd0 : d ≠ 0 := fun h0 => by simp [h0] at hd
  have h1 := ord_algebraMap_nonneg hx hs0
  have h2 := ord_algebraMap_nonneg hx hd0
  have hsum := Scheme.ord_mul (x := x)
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hs0)
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd0)
  rw [← map_mul, hd, map_one, scheme_ord_one] at hsum
  rw [hs] at h1 hsum
  omega

/-- The local ring at a point where `t` has positive order is not all of `F`. -/
lemma stalkValuationSubring_ne_top (h : 0 < X.ord t x) : stalkValuationSubring x ≠ ⊤ := by
  intro htop
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at h
  have hmem : t⁻¹ ∈ stalkValuationSubring x := htop ▸ ValuationSubring.mem_top _
  obtain ⟨s, hs⟩ := (mem_stalkValuationSubring_iff x _).1 hmem
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [map_zero] at hs
    exact inv_ne_zero ht0 hs.symm
  have h1 := ord_algebraMap_nonneg hx hs0
  rw [hs] at h1
  have h2 := Scheme.ord_mul (x := x) ht0 (inv_ne_zero ht0)
  rw [mul_inv_cancel₀ ht0, scheme_ord_one] at h2
  omega

variable [FiniteDimensional Ω⟮t⟯ X.functionField]

set_option maxHeartbeats 1000000 in
/-- **The order at `x` is the multiplicity of the prime below.** -/
theorem ord_eq_multiplicity (ht : Transcendental Ω t)
    (hΩ : ∀ c : Ω, algebraMap Ω X.functionField c ∈ stalkValuationSubring x)
    (h : 0 < X.ord t x) :
    X.ord t x = (multiplicity
      (primeBelow (stalkValuationSubring x)
        (intClosure_le _ hΩ (mem_stalkValuationSubring_of_ord_nonneg hx h.le)))
      (Ideal.span {tB Ω t}) : ℤ) := by
  set V := stalkValuationSubring x
  set B := intClosure Ω t
  have hBV := intClosure_le V hΩ (mem_stalkValuationSubring_of_ord_nonneg hx h.le)
  have htB0 : tB Ω t ≠ 0 := fun h0 => ht.ne_zero (congrArg Subtype.val h0)
  have ht0 : t ≠ 0 := ht.ne_zero
  have hne : primeBelow V hBV ≠ ⊥ := by
    intro h0
    have hmem : tB Ω t ∈ primeBelow V hBV := mem_maximalIdeal_of_ord_pos hx h
    rw [h0, Ideal.mem_bot] at hmem
    exact htB0 hmem
  set q := heightOneBelow V hBV hne
  have hVeq : q.valuationSubringAtPrime X.functionField = V :=
    valuationSubringAtPrime_eq V hBV hne (stalkValuationSubring_ne_top hx h)
  obtain ⟨s, hs⟩ := exists_algebraMap_eq_of_ord_nonneg hx h.le
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [map_zero] at hs
    exact ht0 hs.symm
  let e1 : X.presheaf.stalk x ≃+* V := stalkEquivValuationSubring x
  let e2 : V ≃+* q.valuationSubringAtPrime X.functionField :=
    RingEquiv.subringCongr (congrArg ValuationSubring.toSubring hVeq.symm)
  let e3 : q.valuationSubringAtPrime X.functionField ≃+* Localization.AtPrime q.asIdeal :=
    (IsLocalization.algEquiv q.asIdeal.primeCompl _ _).toRingEquiv
  let e := e1.trans (e2.trans e3)
  have h12 : e2 (e1 s) = algebraMap B (q.valuationSubringAtPrime X.functionField) (tB Ω t) :=
    Subtype.ext (by
      change algebraMap _ X.functionField s = _
      rw [hs]
      rfl)
  have hes : e s = algebraMap B (Localization.AtPrime q.asIdeal) (tB Ω t) := by
    change e3 (e2 (e1 s)) = _
    rw [h12]
    exact (IsLocalization.algEquiv q.asIdeal.primeCompl _ _).commutes (tB Ω t)
  have : IsDiscreteValuationRing (Localization.AtPrime q.asIdeal) := ChartOrder.isDVR_localization q
  have hinj := IsLocalization.injective (Localization.AtPrime q.asIdeal)
    q.asIdeal.primeCompl_le_nonZeroDivisors
  have ha' : algebraMap B (Localization.AtPrime q.asIdeal) (tB Ω t) ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 htB0
  rw [Scheme.ord_eq_iff hx ht0, ordHom_eq_ordFrac hx]
  conv_lhs => rw [← hs]
  rw [Ring.ordFrac_eq_ord _ hs0,
    Ring.ordMonoidWithZeroHom_eq_ord (mem_nonZeroDivisors_of_ne_zero hs0),
    ← ChartOrder.ord_ringEquiv (B := Localization.AtPrime q.asIdeal) e s, hes,
    ← Ring.ordMonoidWithZeroHom_eq_ord (mem_nonZeroDivisors_of_ne_zero ha'),
    Ring.ordMonoidWithZeroHom_eq_intValuation (mem_nonZeroDivisors_of_ne_zero ha'),
    ChartOrder.intValuation_localization q _ htB0,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ htB0]
  rw [← WithZero.exp_neg, neg_neg]
  rfl

end RamanujanWeil.PoleBound
