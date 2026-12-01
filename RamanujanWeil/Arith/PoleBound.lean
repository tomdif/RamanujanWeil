import StacksFrontier.NumberTheory.Adeles.GlobalFunctionField.PolynomialSubring
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-!
# The pole bound: `Σ_V ord_V(t) ≤ [F : Ω(t)]`

Let `F / Ω` be a field extension and `t ∈ F` transcendental with `[F : Ω(t)]` finite. Let `B` be
the integral closure of `Ω[t]` in `F` (a Dedekind domain, finite and free over `Ω[t]` of rank
`[F : Ω(t)]`; `Stacks.Adeles.GlobalFunctionField.intClosure`, for any field `Ω`).

For a valuation subring `V ≠ F` of `F` containing `B`, the prime `Q_V = B ∩ 𝔪_V` is nonzero
and `V = B_{Q_V}` (`valuationSubringAtPrime_eq`, by Mathlib's
`ValuationSubring.eq_of_le_of_ne_top`). Hence distinct `V` give distinct `Q_V`. For a finite set
of such `V` containing `Ω` and in which `t` is a nonunit, the primes `Q_V` lie over `(t)`, and the
fundamental identity `Σ_{Q | (t)} e_Q f_Q = [F : Ω(t)]`
(`Ideal.sum_ramification_inertia_eq_finrank`) gives

    Σ_V multiplicity Q_V (t) ≤ [F : Ω(t)]        (`sum_multiplicity_le_finrank`).

On a curve, the `V` are the local rings at the zeros of `t`, and `multiplicity Q_V (t) = ord_V t`,
so this says `deg (t)_0 ≤ [F : Ω(t)]` (the scheme-theoretic reading is in a separate file).
-/

open Polynomial IntermediateField IsDedekindDomain IsLocalRing
open Stacks.Adeles.GlobalFunctionField IntermediateField.algebraAdjoinAdjoin

namespace RamanujanWeil.PoleBound

universe u

section Below

set_option linter.unusedSectionVars false

variable {F : Type u} [Field F] {B : Type u} [CommRing B] [IsDedekindDomain B] [Algebra B F]
  [IsFractionRing B F]

/-- The map `B → V` when `B ⊆ V` inside `F`. -/
def toV (V : ValuationSubring F) (hB : ∀ b : B, algebraMap B F b ∈ V) : B →+* V :=
  (algebraMap B F).codRestrict V.toSubring hB

@[simp] lemma coe_toV (V : ValuationSubring F) (hB : ∀ b : B, algebraMap B F b ∈ V) (b : B) :
    (toV V hB b : F) = algebraMap B F b := rfl

/-- The prime `Q_V = B ∩ 𝔪_V`. -/
def primeBelow (V : ValuationSubring F) (hB : ∀ b : B, algebraMap B F b ∈ V) : Ideal B :=
  (maximalIdeal V).comap (toV V hB)

instance primeBelow_isPrime (V : ValuationSubring F) (hB : ∀ b : B, algebraMap B F b ∈ V) :
    (primeBelow V hB).IsPrime :=
  Ideal.comap_isPrime _ _

lemma mem_primeBelow_iff (V : ValuationSubring F) (hB : ∀ b : B, algebraMap B F b ∈ V) (b : B) :
    b ∈ primeBelow V hB ↔ toV V hB b ∈ maximalIdeal V := Iff.rfl

/-- The height-one prime `Q_V`, when it is nonzero. -/
def heightOneBelow (V : ValuationSubring F) (hB : ∀ b : B, algebraMap B F b ∈ V)
    (hne : primeBelow V hB ≠ ⊥) : HeightOneSpectrum B :=
  ⟨primeBelow V hB, inferInstance, hne⟩

/-- **A proper valuation subring containing a Dedekind domain is its localization at the prime
below.** -/
theorem valuationSubringAtPrime_eq (V : ValuationSubring F) (hB : ∀ b : B, algebraMap B F b ∈ V)
    (hne : primeBelow V hB ≠ ⊥) (hV : V ≠ ⊤) :
    (heightOneBelow V hB hne).valuationSubringAtPrime F = V := by
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ hV
  rintro x ⟨a, s, hs, rfl⟩
  have hs' : toV V hB s ∉ maximalIdeal V := hs
  have hu : IsUnit (toV V hB s) := by
    by_contra h
    exact hs' ((mem_maximalIdeal _).2 h)
  have hinv : (algebraMap B F s)⁻¹ ∈ V := by
    obtain ⟨w, hw⟩ := hu
    have h1 : ((w : V) : F) * ((w⁻¹ : Vˣ) : V) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv]; rfl
    rw [hw, coe_toV] at h1
    rw [← eq_inv_of_mul_eq_one_right h1]
    exact ((w⁻¹ : Vˣ) : V).2
  exact V.mul_mem _ _ (hB a) hinv

/-- **Distinct valuation subrings have distinct primes below.** -/
theorem eq_of_primeBelow_eq {V W : ValuationSubring F} (hBV : ∀ b : B, algebraMap B F b ∈ V)
    (hBW : ∀ b : B, algebraMap B F b ∈ W) (hneV : primeBelow V hBV ≠ ⊥) (hV : V ≠ ⊤) (hW : W ≠ ⊤)
    (h : primeBelow V hBV = primeBelow W hBW) : V = W := by
  have hneW : primeBelow W hBW ≠ ⊥ := h ▸ hneV
  rw [← valuationSubringAtPrime_eq V hBV hneV hV, ← valuationSubringAtPrime_eq W hBW hneW hW]
  have : heightOneBelow V hBV hneV = heightOneBelow W hBW hneW := HeightOneSpectrum.ext h
  rw [this]

end Below

section Sum

variable (Ω : Type u) {F : Type u} [Field Ω] [Field F] [Algebra Ω F] (t : F)

/-- `t` as an element of `Ω[t]`. -/
def tA : polySubalg Ω t := ⟨t, Algebra.self_mem_adjoin_singleton Ω t⟩

/-- `t` as an element of the integral closure `B` of `Ω[t]`. -/
def tB [FiniteDimensional Ω⟮t⟯ F] : intClosure Ω t := algebraMap _ _ (tA Ω t)

lemma coe_tB [FiniteDimensional Ω⟮t⟯ F] : ((tB Ω t : intClosure Ω t) : F) = t := rfl

variable {Ω t}

lemma isMaximal_span_tA (ht : Transcendental Ω t) : (Ideal.span {tA Ω t}).IsMaximal := by
  have hX : polySubalgEquiv ht X = tA Ω t := Subtype.ext (by simp [tA])
  have hirr : Irreducible (tA Ω t) := by
    rw [← hX]
    exact (MulEquiv.irreducible_iff (polySubalgEquiv ht).toMulEquiv).2 Polynomial.irreducible_X
  exact PrincipalIdealRing.isMaximal_of_irreducible hirr

variable [FiniteDimensional Ω⟮t⟯ F]

lemma finrank_intClosure' :
    Module.finrank (polySubalg Ω t) (intClosure Ω t) = Module.finrank Ω⟮t⟯ F := by
  have : IsLocalization (Algebra.algebraMapSubmonoid (intClosure Ω t)
      (nonZeroDivisors (polySubalg Ω t))) F :=
    IsIntegralClosure.isLocalization (polySubalg Ω t) Ω⟮t⟯ F (intClosure Ω t)
  let b := Module.Free.chooseBasis (polySubalg Ω t) (intClosure Ω t)
  let b' := Module.Basis.localizationLocalization Ω⟮t⟯ (nonZeroDivisors (polySubalg Ω t)) F b
  rw [Module.finrank_eq_card_chooseBasisIndex, Module.finrank_eq_card_basis b']

/-- The integral closure of `Ω[t]` lies in every valuation subring containing `Ω` and `t`. -/
lemma intClosure_le (V : ValuationSubring F) (hΩ : ∀ c : Ω, algebraMap Ω F c ∈ V) (htV : t ∈ V)
    (b : intClosure Ω t) : algebraMap (intClosure Ω t) F b ∈ V := by
  have hA : ∀ a : polySubalg Ω t, (a : F) ∈ V := by
    intro a
    have hle : polySubalg Ω t ≤ { V.toSubring with algebraMap_mem' := hΩ } :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 htV)
    exact hle a.2
  obtain ⟨q, hqm, hq⟩ := (mem_integralClosure_iff _ _).1 b.2
  let φ : polySubalg Ω t →+* V := (algebraMap (polySubalg Ω t) F).codRestrict V.toSubring hA
  have hint : IsIntegral V (b : F) := ⟨q.map φ, hqm.map φ, by
    rw [eval₂_map]
    exact hq⟩
  obtain ⟨v, hv⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := F)).1 hint
  show (b : F) ∈ V
  rw [← hv]
  exact v.2

/-- **The pole bound.** For a finite family `(V_i)_{i ∈ s}` of distinct valuation subrings
`V_i ≠ F`, each containing `Ω` and `t` with `t` a nonunit of `V_i`, the multiplicities of the
primes `Q_{V_i}` in `(t)` add up to at most `[F : Ω(t)]`. -/
theorem sum_multiplicity_le_finrank {ι : Type*} (ht : Transcendental Ω t) (s : Finset ι)
    (V : ι → ValuationSubring F) (hVinj : Set.InjOn V s)
    (hΩ : ∀ i ∈ s, ∀ c : Ω, algebraMap Ω F c ∈ V i) (htV : ∀ i ∈ s, t ∈ V i)
    (hnu : ∀ i (hi : i ∈ s), (⟨t, htV i hi⟩ : V i) ∈ maximalIdeal (V i))
    (hV : ∀ i ∈ s, V i ≠ ⊤) :
    ∑ i ∈ s.attach,
        multiplicity (primeBelow (V i.1) (intClosure_le (V i.1) (hΩ i.1 i.2) (htV i.1 i.2)))
          (Ideal.span {tB Ω t}) ≤ Module.finrank Ω⟮t⟯ F := by
  classical
  set A := polySubalg Ω t
  set B := intClosure Ω t
  set p : Ideal A := Ideal.span {tA Ω t} with hp
  have hpm : p.IsMaximal := isMaximal_span_tA ht
  set Q : s → Ideal B := fun i =>
    primeBelow (V i.1) (intClosure_le (V i.1) (hΩ i.1 i.2) (htV i.1 i.2))
  have htQ : ∀ i : s, tB Ω t ∈ Q i := fun i => hnu i.1 i.2
  have htB0 : tB Ω t ≠ 0 := fun h => ht.ne_zero (congrArg Subtype.val h)
  have hQne : ∀ i : s, Q i ≠ ⊥ := fun i h => htB0 (by
    have := htQ i
    rwa [h, Ideal.mem_bot] at this)
  have hlies : ∀ i : s, (Q i).LiesOver p := fun i => by
    refine ⟨(hpm.eq_of_le (Ideal.IsPrime.ne_top (Ideal.comap_isPrime _ _)) ?_)⟩
    rw [hp, Ideal.span_le, Set.singleton_subset_iff]
    exact htQ i
  let g : s → p.primesOver B := fun i => ⟨Q i, inferInstance, hlies i⟩
  have hginj : Function.Injective g := by
    intro i j h
    exact Subtype.ext (hVinj i.2 j.2 (eq_of_primeBelow_eq _ _ (hQne i) (hV i.1 i.2) (hV j.1 j.2)
      (congrArg Subtype.val h)))
  have hmap : p.map (algebraMap A B) = Ideal.span {tB Ω t} := by
    rw [hp, Ideal.map_span, Set.image_singleton]
    rfl
  have hmap0 : p.map (algebraMap A B) ≠ ⊥ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_bot]
    exact htB0
  have he : ∀ i : s, (g i).1.ramificationIdx A = multiplicity (Q i) (Ideal.span {tB Ω t}) := by
    intro i
    have := hlies i
    rw [← hmap]
    exact Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (p := p) (q := Q i) hmap0
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p B
  rw [finrank_intClosure'] at hsum
  rw [← hsum]
  calc ∑ i ∈ s.attach, multiplicity (Q i) (Ideal.span {tB Ω t})
      = ∑ i ∈ s.attach, (g i).1.ramificationIdx A := Finset.sum_congr rfl fun i _ => (he i).symm
    _ ≤ ∑ i ∈ s.attach, (g i).1.ramificationIdx A * (g i).1.inertiaDeg A :=
        Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos _ _)
    _ = ∑ q ∈ s.attach.image g, q.1.ramificationIdx A * q.1.inertiaDeg A :=
        (Finset.sum_image (f := fun q : p.primesOver B => q.1.ramificationIdx A * q.1.inertiaDeg A)
          fun x _ y _ h => hginj h).symm
    _ ≤ ∑ q : p.primesOver B, q.1.ramificationIdx A * q.1.inertiaDeg A :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end Sum

end RamanujanWeil.PoleBound
