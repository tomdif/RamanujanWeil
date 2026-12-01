import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.ClassGroup.Basic

/-!
# Divisors on a Dedekind domain and its ideal class group

For a Dedekind domain `R`, the map from divisors `∑ n_v [v]` (finitely supported functions on
the height-one primes) to the ideal class group, `[v] ↦ class of v`, kills the divisor of every
nonzero `a ∈ R`, because `(a) = ∏ v^{val_v(a)}` is principal.

This is the algebraic core of the assembly step of `ChartDivisorClass`
(`docs/ARITH_DEURING_G7_CHARTDEDEKIND.md`, item 4).
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors

namespace RamanujanWeil.ChartClassGroup

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- A height-one prime as a nonzero ideal. -/
def nz (v : HeightOneSpectrum R) : (Ideal R)⁰ :=
  ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩

/-- The class of a height-one prime. -/
noncomputable def cls (v : HeightOneSpectrum R) : ClassGroup R := ClassGroup.mk0 (nz v)

/-- Divisors to the class group: `∑ n_v [v] ↦ ∏ [v]^{n_v}`. -/
noncomputable def divClass : (HeightOneSpectrum R →₀ ℤ) →+ Additive (ClassGroup R) :=
  Finsupp.liftAddHom fun v => zmultiplesHom _ (Additive.ofMul (cls v))

@[simp]
lemma divClass_single (v : HeightOneSpectrum R) (n : ℤ) :
    divClass (Finsupp.single v n) = n • Additive.ofMul (cls v) := by
  simp [divClass]

/-- The exponent of `v` in `I`. -/
noncomputable abbrev cnt (v : HeightOneSpectrum R) (I : Ideal R) : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk I).factors

lemma finSupp (I : Ideal R) (hI : I ≠ 0) :
    (Function.mulSupport fun v : HeightOneSpectrum R => v.maxPowDividing I).Finite :=
  Ideal.hasFiniteMulSupport hI

/-- The divisor of a nonzero ideal: `v ↦ val_v(I)`. -/
noncomputable def divOfIdeal (I : Ideal R) (hI : I ≠ 0) : HeightOneSpectrum R →₀ ℤ :=
  Finsupp.onFinset (finSupp I hI).toFinset (fun v => (cnt v I : ℤ)) (by
    intro v hv
    rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
    intro h1
    apply hv
    have : cnt v I = 0 := by
      by_contra hne
      apply v.ne_bot
      have hpow : v.asIdeal ^ cnt v I = 1 := h1
      have hle : v.asIdeal ^ cnt v I ≤ v.asIdeal := Ideal.pow_le_self hne
      rw [hpow, Ideal.one_eq_top] at hle
      exact absurd (top_le_iff.1 hle) v.isPrime.ne_top
    simp [this])

/-- **The class of a nonzero ideal is the image of its divisor.** -/
theorem divClass_divOfIdeal (I : Ideal R) (hI : I ≠ 0) :
    divClass (divOfIdeal I hI) =
      Additive.ofMul (ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩) := by
  classical
  set S := (finSupp I hI).toFinset
  -- the divisor as a finite sum of singletons
  have hsum : divOfIdeal I hI = ∑ v ∈ S, Finsupp.single v (cnt v I : ℤ) := by
    ext w
    simp only [divOfIdeal, Finsupp.onFinset_apply, Finsupp.finsetSum_apply,
      Finsupp.single_apply]
    rw [Finset.sum_eq_single w (fun b _ hb => if_neg hb) (fun hw => ?_), if_pos rfl]
    rw [if_pos rfl]
    rw [Set.Finite.mem_toFinset, Function.mem_mulSupport, not_not] at hw
    have : cnt w I = 0 := by
      by_contra hne
      apply w.isPrime.ne_top
      have hle : w.asIdeal ^ cnt w I ≤ w.asIdeal := Ideal.pow_le_self hne
      have hpow : w.asIdeal ^ cnt w I = 1 := hw
      rw [hpow, Ideal.one_eq_top] at hle
      exact top_le_iff.1 hle
    simp [this]
  -- the ideal as a finite product
  have hprod : (∏ v ∈ S, (nz v) ^ cnt v I : (Ideal R)⁰) =
      ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ := by
    apply Subtype.ext
    rw [Submonoid.coe_finsetProd]
    simp only [SubmonoidClass.coe_pow, nz]
    have hsub : (Function.mulSupport fun v : HeightOneSpectrum R => v.maxPowDividing I) ⊆
        (S : Set (HeightOneSpectrum R)) := by
      simp [S, Set.Finite.coe_toFinset]
    calc (∏ v ∈ S, v.asIdeal ^ cnt v I) = ∏ᶠ v : HeightOneSpectrum R, v.maxPowDividing I :=
          (finprod_eq_prod_of_mulSupport_subset (fun v : HeightOneSpectrum R => v.maxPowDividing I)
            hsub).symm
      _ = I := Ideal.finprod_heightOneSpectrum_factorization hI
  rw [hsum, map_sum, ← hprod, map_prod]
  simp only [divClass_single, map_pow, cls]
  rw [ofMul_prod]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ofMul_pow, natCast_zsmul]

/-- **A principal ideal has trivial divisor class.** -/
theorem divClass_divOfIdeal_span (a : R) (ha : Ideal.span {a} ≠ 0) :
    divClass (divOfIdeal (Ideal.span {a}) ha) = 0 := by
  rw [divClass_divOfIdeal, ClassGroup.mk0_eq_one_iff _ |>.2 ⟨⟨a, rfl⟩⟩]
  rfl

end RamanujanWeil.ChartClassGroup
