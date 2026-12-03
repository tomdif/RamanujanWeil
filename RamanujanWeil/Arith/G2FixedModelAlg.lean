import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import StacksFrontier.RingTheory.DimensionFormula.OneGeneratorStep

/-!
# `K` is algebraically closed in `K(x, y)` (the field-theoretic input of `Genus2FixedModel`)

Let `K ⊆ Ω ⊆ F` with `Ω` algebraically closed, `x ∈ F` transcendental over `Ω`, `y ∉ Ω(x)` with
`y² + a y = b`, `a, b ∈ K(x)`. Every element of `F₀ = K(x, y)` algebraic over `K` lies in `K`
(`mem_bot_of_isAlgebraic`).

Proof: such `z` is algebraic over the algebraically closed `Ω`, so `z = c ∈ Ω`. Writing
`z = A + B y` with `A, B ∈ K(x)` (reduce modulo the quadratic), `y ∉ Ω(x)` forces `B = 0`, so
`z = A ∈ K(x)`. An element of `K(x) ≅ K(X)` outside `K` is transcendental over `K`
(`RatFunc.transcendental_of_ne_C`), so `z ∈ K`.

By Stacks 054Q (`geometricallyIrreducible_tfae_functionField`) this is what makes the model of
`F₀` geometrically irreducible.
-/

open Polynomial IntermediateField

namespace RamanujanWeil.G2FixedModel

variable {K Ω F : Type*} [Field K] [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra K Ω]
  [Algebra Ω F] [Algebra K F] [IsScalarTower K Ω F]

/-- An element of `F` algebraic over the algebraically closed `Ω` is a constant. -/
lemma exists_eq_algebraMap {z : F} (hz : IsAlgebraic Ω z) : ∃ c : Ω, algebraMap Ω F c = z := by
  have hint := hz.isIntegral
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible hint)
  exact minpoly.mem_range_of_degree_eq_one Ω z hdeg

/-- Elements of `K(x)(y)` are `A + B y`. -/
lemma exists_add_mul {x y a b : F} (ha : a ∈ K⟮x⟯) (hb : b ∈ K⟮x⟯) (hrel : y ^ 2 + a * y = b)
    {z : F} (hz : z ∈ IntermediateField.adjoin K {x, y}) :
    ∃ A ∈ K⟮x⟯, ∃ B ∈ K⟮x⟯, z = A + B * y := by
  set E := K⟮x⟯
  let q : E[X] := X ^ 2 + C ⟨a, ha⟩ * X - C ⟨b, hb⟩
  have hqm : q.Monic := by
    simp only [q]
    monicity!
  have hqdeg : q.natDegree = 2 := by
    simp only [q]
    compute_degree!
  have hqy : aeval y q = 0 := by
    simp only [q, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
    change y ^ 2 + a * y - b = 0
    rw [hrel, sub_self]
  have hint : IsIntegral E y := ⟨q, hqm, by rwa [← aeval_def]⟩
  have hz' : z ∈ E⟮y⟯ := by
    rw [← adjoin_simple_adjoin_simple] at hz
    exact hz
  rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hz'
  obtain ⟨p, rfl⟩ := hz'
  have hdiv := modByMonic_add_div p q
  set r := p %ₘ q
  have hr : r.natDegree < 2 := by
    have := natDegree_modByMonic_lt p hqm (by intro h; rw [h, natDegree_one] at hqdeg; norm_num at hqdeg)
    rwa [hqdeg] at this
  have hval : (aeval y : E[X] →ₐ[E] F) p = aeval y r := by
    conv_lhs => rw [← hdiv]
    rw [map_add, map_mul, hqy, zero_mul, add_zero]
  refine ⟨(r.coeff 0 : F), (r.coeff 0).2, (r.coeff 1 : F), (r.coeff 1).2, ?_⟩
  change (AlgHom.toRingHom (aeval y)) p = _
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hval, aeval_eq_sum_range' (n := 2) hr]
  simp [Finset.sum_range_succ, Algebra.smul_def]

variable (K) in
/-- **`K` is algebraically closed in `K(x, y)`.** -/
theorem mem_bot_of_isAlgebraic {x y a b : F} (hx : Transcendental Ω x) (hy : y ∉ Ω⟮x⟯)
    (ha : a ∈ K⟮x⟯) (hb : b ∈ K⟮x⟯) (hrel : y ^ 2 + a * y = b) {z : F}
    (hz : z ∈ IntermediateField.adjoin K {x, y}) (halg : IsAlgebraic K z) :
    z ∈ (⊥ : IntermediateField K F) := by
  obtain ⟨c, hc⟩ := exists_eq_algebraMap (Ω := Ω) (halg.tower_top Ω)
  obtain ⟨A, hA, B, hB, hzAB⟩ := exists_add_mul ha hb hrel hz
  have hle : ∀ w ∈ K⟮x⟯, w ∈ Ω⟮x⟯ := by
    intro w hw
    have h : K⟮x⟯ ≤ (Ω⟮x⟯).restrictScalars K :=
      adjoin_simple_le_iff.2 (mem_adjoin_simple_self Ω x)
    exact h hw
  -- `B = 0`
  have hB0 : B = 0 := by
    by_contra hB0
    apply hy
    have : y = (algebraMap Ω F c - A) / B := by
      rw [eq_div_iff hB0, hc, hzAB]
      ring
    rw [this]
    exact (Ω⟮x⟯).div_mem ((Ω⟮x⟯).sub_mem (IntermediateField.algebraMap_mem _ c) (hle A hA)) (hle B hB)
  rw [hB0, zero_mul, add_zero] at hzAB
  rw [hzAB] at halg ⊢
  -- `A ∈ K(x)` algebraic over `K` is in `K`
  have hxK : Transcendental K x := fun h => hx (h.tower_top Ω)
  let e := RatFunc.algEquivOfTranscendental x hxK
  obtain ⟨r, hr⟩ := e.surjective ⟨A, hA⟩
  by_cases hrc : ∃ c', r = RatFunc.C c'
  · obtain ⟨c', rfl⟩ := hrc
    have : (e (RatFunc.C c') : F) = algebraMap K F c' := by
      rw [← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
      rfl
    rw [hr] at this
    rw [show A = algebraMap K F c' from this]
    exact IntermediateField.algebraMap_mem _ c'
  · exfalso
    have htr := RatFunc.transcendental_of_ne_C r hrc
    have : Transcendental K (e r) := fun h => htr (by
      simpa using h.algHom e.symm.toAlgHom)
    rw [hr] at this
    exact this ((IntermediateField.isAlgebraic_iff (x := (⟨A, hA⟩ : K⟮x⟯))).2 halg)

section Model

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

/-- `y` is quadratic over `K(x)`. -/
lemma isIntegral_y {x y a b : F} (ha : a ∈ K⟮x⟯) (hb : b ∈ K⟮x⟯) (hrel : y ^ 2 + a * y = b) :
    IsIntegral K⟮x⟯ y := by
  let q : K⟮x⟯[X] := X ^ 2 + C ⟨a, ha⟩ * X - C ⟨b, hb⟩
  refine ⟨q, by simp only [q]; monicity!, ?_⟩
  rw [← aeval_def]
  simp only [q, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
  change y ^ 2 + a * y - b = 0
  rw [hrel, sub_self]

/-- **`K(x)(y)` has transcendence degree one over `K`.** -/
lemma trdeg_eq_one {x y a b : F} (hx : Transcendental K x) (ha : a ∈ K⟮x⟯) (hb : b ∈ K⟮x⟯)
    (hrel : y ^ 2 + a * y = b) : Algebra.trdeg K (K⟮x⟯⟮y⟯) = 1 := by
  have h1 : Algebra.trdeg K K⟮x⟯ = 1 :=
    (RatFunc.algEquivOfTranscendental x hx).trdeg_eq.symm.trans (ratFunc_trdeg_eq_one K)
  have : Algebra.IsAlgebraic K⟮x⟯ K⟮x⟯⟮y⟯ :=
    IntermediateField.isAlgebraic_adjoin_simple (isIntegral_y ha hb hrel)
  have h0 : Algebra.trdeg K⟮x⟯ K⟮x⟯⟮y⟯ = 0 := trdeg_eq_zero
  have := trdeg_add_eq K K⟮x⟯ (A := K⟮x⟯⟮y⟯)
  rw [h1, h0, add_zero] at this
  exact this.symm

/-- **`K(x)(y)` is essentially of finite type over `K`.** -/
lemma essFiniteType {x y a b : F} (ha : a ∈ K⟮x⟯) (hb : b ∈ K⟮x⟯) (hrel : y ^ 2 + a * y = b) :
    Algebra.EssFiniteType K (K⟮x⟯⟮y⟯) := by
  have : Algebra.EssFiniteType K K⟮x⟯ :=
    IntermediateField.essFiniteType_iff.2
      (IntermediateField.fg_adjoin_of_finite (Set.finite_singleton x))
  have : FiniteDimensional K⟮x⟯ K⟮x⟯⟮y⟯ :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_y ha hb hrel)
  exact Algebra.EssFiniteType.comp K K⟮x⟯ K⟮x⟯⟮y⟯

end Model

end RamanujanWeil.G2FixedModel

#print axioms RamanujanWeil.G2FixedModel.mem_bot_of_isAlgebraic
