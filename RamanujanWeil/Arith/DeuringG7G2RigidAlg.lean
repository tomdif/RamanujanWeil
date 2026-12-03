import RamanujanWeil.Arith.DeuringG7Genus2DescentLang
import RamanujanWeil.Arith.DeuringG7Genus2ExistAlg
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# A3-ord, G7 C-descent: rigidity of hyperelliptic presentations, the algebra

`docs/ARITH_DEURING_G7_G2RIGID.md` §1. Let `L` be a field over `K̄` and `(x, y)`, `(x', y')` two
hyperelliptic presentations (`Pres`) of `L`. This file proves, Frobenius-free and scheme-free,
that the two presentations differ by a model change as soon as

* **(U)** `x' ∈ K̄(x)` and `x ∈ K̄(x')` (the hyperelliptic subfields agree), and
* **(N)** `(x, y)` and the inverted presentation `(x⁻¹, y x⁻³)` are *normal*
  (`IsNormalPres`): every element of `L` integral over `K̄[x]` lies in `K̄[x] ⊕ K̄[x] y`.

Main results:

* `mob_of_mem`: (U) gives `x' = (a x + b)/(c x + d)`, `ad − bc ≠ 0` (Lüroth in degree one,
  via `RatFunc.finrank_eq_max_natDegree`).
* `homog`, `aeval_homog`: `(c x + d)ⁿ p(x')` is a polynomial of degree `≤ n` in `x`.
* `exists_cubic_of_quad`: under (N), a solution `z` of `z² + A(x) z = B(x)` with `deg A ≤ 3`,
  `deg B ≤ 6` is `e y + p(x)` with `deg p ≤ 3` (integrality over `K̄[x]` and, after dividing
  by `x³`, over `K̄[x⁻¹]`; then compare coefficients in the basis `1, y` over `K̄(x)`).
* **`rigid_of_normal`**: (U) and (N) give the model change
  `x' (c x + d) = a x + b`, `y' (c x + d)³ = e y + p(x)`.
-/

open Polynomial

universe u v

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.Genus2Descent.Rigid

open RamanujanWeil.Arith.Deuring.Geom.G7.Genus2Descent

set_option linter.unusedSectionVars false

/-! ## Möbius homogenization -/

section Homog

variable {F : Type*} [Field F]

/-- `Σ_{i ≤ n} p_i (a X + b)^i (c X + d)^{n-i}`, i.e. `(c X + d)ⁿ p((a X + b)/(c X + d))`. -/
def homog (n : ℕ) (a b c d : F) (p : F[X]) : F[X] :=
  ∑ i ∈ Finset.range (n + 1), C (p.coeff i) * (C a * X + C b) ^ i * (C c * X + C d) ^ (n - i)

theorem natDegree_lin_le (a b : F) : (C a * X + C b : F[X]).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by rw [natDegree_C]; omega))

theorem natDegree_lin_pow_le (a b : F) (i : ℕ) : ((C a * X + C b : F[X]) ^ i).natDegree ≤ i := by
  refine natDegree_pow_le.trans ?_
  calc i * (C a * X + C b : F[X]).natDegree ≤ i * 1 := Nat.mul_le_mul_left _ (natDegree_lin_le a b)
    _ = i := mul_one i

theorem natDegree_homog_le (n : ℕ) (a b c d : F) (p : F[X]) :
    (homog n a b c d p).natDegree ≤ n := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine natDegree_mul_le.trans ?_
  have h1 : (C (p.coeff i) * (C a * X + C b) ^ i).natDegree ≤ i :=
    (natDegree_C_mul_le _ _).trans (natDegree_lin_pow_le a b i)
  have h2 := natDegree_lin_pow_le c d (n - i)
  omega

variable {A : Type*} [Field A] [Algebra F A]

theorem aeval_homog (n : ℕ) (a b c d : F) {p : F[X]} (hp : p.natDegree ≤ n) {x x' : A}
    (hx : x' * (algebraMap F A c * x + algebraMap F A d) =
      algebraMap F A a * x + algebraMap F A b) :
    aeval x (homog n a b c d p) =
      (algebraMap F A c * x + algebraMap F A d) ^ n * aeval x' p := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum, homog, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [map_mul, map_pow, aeval_C, map_add, aeval_X, Algebra.smul_def]
  rw [← hx, mul_pow, ← pow_mul_pow_sub (algebraMap F A c * x + algebraMap F A d) hi']
  ring

end Homog

/-! ## Elementary facts about a transcendental element -/

section Trans

variable {F : Type*} [Field F] {A : Type*} [Field A] [Algebra F A]

theorem lin_ne_zero {x : A} (hx : Transcendental F x) {c d : F} (hcd : ¬ (c = 0 ∧ d = 0)) :
    algebraMap F A c * x + algebraMap F A d ≠ 0 := by
  intro h0
  have h1 : aeval x (C c * X + C d) = 0 := by simpa using h0
  have h2 := (transcendental_iff.1 hx) _ h1
  apply hcd
  constructor
  · simpa using congrArg (fun q => q.coeff 1) h2
  · simpa using congrArg (fun q => q.coeff 0) h2

/-- **`p(x) = xⁿ p'(1/x)` forces `deg p ≤ n`.** -/
theorem natDegree_le_of_aeval_eq {x : A} (hx : Transcendental F x) {n : ℕ} {P P' : F[X]}
    (h : aeval x P = x ^ n * aeval x⁻¹ P') : P.natDegree ≤ n := by
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ isAlgebraic_zero)
  by_cases hP : P = 0
  · rw [hP]; simp
  set m := P'.natDegree
  have h1 := Genus2.Exist.aeval_inv_mul_pow (K := F) hx0 m P' le_rfl
  have h2 : aeval x (X ^ m * P - X ^ n * reflect m P') = 0 := by
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, h, ← h1]
    ring
  have h3 := (transcendental_iff.1 hx) _ h2
  rw [sub_eq_zero] at h3
  have h4 := congrArg natDegree h3
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hP, natDegree_X_pow] at h4
  have h5 : (X ^ n * reflect m P' : F[X]).natDegree ≤ n + m := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    have : (reflect m P').natDegree ≤ max m P'.natDegree := natDegree_reflect_le
    have : max m P'.natDegree = m := max_self m
    omega
  omega

end Trans

/-! ## Presentations -/

section Pres

variable {K : Type u} [Field K] [Fintype K]
variable {L : Type v} [Field L] [Algebra (AlgebraicClosure K) L]

local notation "K̄" => AlgebraicClosure K
local notation "ι" => algebraMap (AlgebraicClosure K) L

variable (K) in
/-- **Normality of a presentation** (finite part): every element of `L` integral over `K̄[x]`
lies in `K̄[x] ⊕ K̄[x] y`. For a genus-2 curve this says the affine model
`y² + h(x) y = f(x)` is normal (Stacks 0BXZ: `K̄[x, y]` is the ring of the affine curve
`φ⁻¹(𝔸¹)`, `φ = x : X → ℙ¹`). -/
def IsNormalPres (x y : L) : Prop :=
  ∀ z : L, (aeval x : (AlgebraicClosure K)[X] →ₐ[AlgebraicClosure K] L).toRingHom.IsIntegralElem z →
    ∃ P Q : (AlgebraicClosure K)[X], z = aeval x P + aeval x Q * y

theorem aeval_mem_of_mem {E : IntermediateField (AlgebraicClosure K) L} {t : L} (ht : t ∈ E)
    (p : (AlgebraicClosure K)[X]) : aeval t p ∈ E := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]; exact mul_mem (E.algebraMap_mem _) (pow_mem ht _)

theorem inv_mem_E (x : L) : x⁻¹ ∈ E K x :=
  inv_mem (IntermediateField.mem_adjoin_simple_self _ x)

/-- Comparing coefficients in the basis `1, y` over `K̄(x)`. -/
theorem eq_of_add_mul_eq {x y : L} (hy : y ∉ E K x) {p q p' q' : L} (hp : p ∈ E K x)
    (hq : q ∈ E K x) (hp' : p' ∈ E K x) (hq' : q' ∈ E K x) (h : p + q * y = p' + q' * y) :
    p = p' ∧ q = q' := by
  by_cases hqq : q = q'
  · subst hqq; exact ⟨by linear_combination h, rfl⟩
  · exfalso
    apply hy
    have hne : q - q' ≠ 0 := sub_ne_zero.mpr hqq
    have : y = (p' - p) / (q - q') := by
      field_simp; linear_combination h
    rw [this]
    exact div_mem (sub_mem hp' hp) (sub_mem hq hq')

/-- A solution of a monic quadratic over `K̄[x]` is integral over `K̄[x]`. -/
theorem isIntegralElem_of_quad {x z : L} {A B : (AlgebraicClosure K)[X]}
    (hz : z ^ 2 + aeval x A * z = aeval x B) :
    (aeval x : (AlgebraicClosure K)[X] →ₐ[AlgebraicClosure K] L).toRingHom.IsIntegralElem z := by
  refine ⟨X ^ 2 + (C A * X - C B), ?_, ?_⟩
  · refine monic_X_pow_add ?_
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (degree_C_mul_X_le A).trans_lt (by norm_num)
    · exact degree_C_le.trans_lt (by norm_num)
  · simp only [eval₂_add, eval₂_X_pow, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    linear_combination hz

/-- **Integral solutions of a degree-`(3, 6)` quadratic.** If `(x, y)` and `(x⁻¹, y x⁻³)` are
normal and `z² + A(x) z = B(x)` with `deg A ≤ 3`, `deg B ≤ 6`, then `z = e y + p(x)` with
`deg p ≤ 3`. -/
theorem exists_cubic_of_quad {x y : L} {h f : (AlgebraicClosure K)[X]} (hP : Pres x y h f)
    (hN : IsNormalPres K x y) (hN' : IsNormalPres K x⁻¹ (y * x⁻¹ ^ 3)) {z : L}
    {A B : (AlgebraicClosure K)[X]} (hA : A.natDegree ≤ 3) (hB : B.natDegree ≤ 6)
    (hz : z ^ 2 + aeval x A * z = aeval x B) :
    ∃ e : AlgebraicClosure K, ∃ p : (AlgebraicClosure K)[X], p.natDegree ≤ 3 ∧
      z = ι e * y + aeval x p := by
  have hx := hP.trans
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ isAlgebraic_zero)
  obtain ⟨P, Q, hPQ⟩ := hN z (isIntegralElem_of_quad hz)
  -- the relation at infinity
  have hA' := Genus2.Exist.aeval_inv_mul_pow (K := AlgebraicClosure K) (inv_ne_zero hx0) 3 A hA
  have hB' := Genus2.Exist.aeval_inv_mul_pow (K := AlgebraicClosure K) (inv_ne_zero hx0) 6 B hB
  rw [inv_inv] at hA' hB'
  have hz' : (z * x⁻¹ ^ 3) ^ 2 + aeval x⁻¹ (reflect 3 A) * (z * x⁻¹ ^ 3) =
      aeval x⁻¹ (reflect 6 B) := by
    rw [← hA', ← hB']
    linear_combination x⁻¹ ^ 6 * hz
  obtain ⟨P', Q', hPQ'⟩ := hN' _ (isIntegralElem_of_quad hz')
  have hz2 : z = x ^ 3 * aeval x⁻¹ P' + aeval x⁻¹ Q' * y := by
    have : z = (z * x⁻¹ ^ 3) * x ^ 3 := by field_simp
    rw [this, hPQ']
    field_simp
  have hxE : x ∈ E K x := IntermediateField.mem_adjoin_simple_self _ x
  have hxiE := inv_mem_E (K := K) x
  obtain ⟨h1, h2⟩ := eq_of_add_mul_eq hP.not_mem (aeval_mem_of_mem hxE P)
    (aeval_mem_of_mem hxE Q) (mul_mem (pow_mem hxE 3) (aeval_mem_of_mem hxiE P'))
    (aeval_mem_of_mem hxiE Q') (hPQ.symm.trans hz2)
  have hdP : P.natDegree ≤ 3 := natDegree_le_of_aeval_eq hx h1
  have hdQ : Q.natDegree ≤ 0 := natDegree_le_of_aeval_eq hx (by rw [h2, pow_zero, one_mul])
  refine ⟨Q.coeff 0, P, hdP, ?_⟩
  rw [hPQ, eq_C_of_natDegree_le_zero hdQ, aeval_C]
  simp only [coeff_C_zero]
  ring

/-- **Lüroth in degree one.** If `K̄(x') = K̄(x)` (as membership both ways), then `x'` is a
Möbius transform of `x`. -/
theorem mob_of_mem {x x' : L} (hx : Transcendental (AlgebraicClosure K) x)
    (hx' : Transcendental (AlgebraicClosure K) x') (h1 : x' ∈ E K x) (h2 : x ∈ E K x') :
    ∃ a b c d : AlgebraicClosure K, a * d - b * c ≠ 0 ∧
      x' * (ι c * x + ι d) = ι a * x + ι b := by
  set φ := RatFunc.algEquivOfTranscendental x hx
  let ψ : RatFunc (AlgebraicClosure K) →ₐ[AlgebraicClosure K] L :=
    (IntermediateField.val _).comp φ.toAlgHom
  have hψX : ψ RatFunc.X = x := by simp [ψ, φ]
  have hψinj : Function.Injective ψ := ψ.toRingHom.injective
  set g := φ.symm ⟨x', h1⟩ with hg
  have hψg : ψ g = x' := by simp [ψ, g]
  have htop : IntermediateField.adjoin (AlgebraicClosure K) {g} = ⊤ := by
    have hmap : (IntermediateField.adjoin (AlgebraicClosure K) {g}).map ψ = E K x' := by
      rw [IntermediateField.adjoin_map, Set.image_singleton, hψg]
    have hxm : x ∈ (IntermediateField.adjoin (AlgebraicClosure K) {g}).map ψ := hmap ▸ h2
    obtain ⟨u, hu, hux⟩ := hxm
    have hu' : u = RatFunc.X := hψinj (hux.trans hψX.symm)
    rw [eq_top_iff, ← RatFunc.adjoin_X, IntermediateField.adjoin_simple_le_iff]
    exact hu' ▸ hu
  have hfr := RatFunc.finrank_eq_max_natDegree g
  rw [htop, IntermediateField.finrank_top] at hfr
  have hn : g.num.natDegree ≤ 1 := by omega
  have hd : g.denom.natDegree ≤ 1 := by omega
  have hnum := eq_X_add_C_of_natDegree_le_one hn
  have hden := eq_X_add_C_of_natDegree_le_one hd
  set a := g.num.coeff 1
  set b := g.num.coeff 0
  set c := g.denom.coeff 1
  set d := g.denom.coeff 0
  have hcd : ¬ (c = 0 ∧ d = 0) := by
    rintro ⟨hc, hd0⟩
    apply g.denom_ne_zero
    rw [hden, hc, hd0]; simp
  have hrel : g * algebraMap _ (RatFunc (AlgebraicClosure K)) g.denom =
      algebraMap _ (RatFunc (AlgebraicClosure K)) g.num := by
    have h0 : algebraMap _ (RatFunc (AlgebraicClosure K)) g.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr g.denom_ne_zero
    have := RatFunc.num_div_denom g
    rw [div_eq_iff h0] at this
    exact this.symm
  have hψp : ∀ p : (AlgebraicClosure K)[X],
      ψ (algebraMap _ (RatFunc (AlgebraicClosure K)) p) = aeval x p := by
    have hcomp : ψ.comp (IsScalarTower.toAlgHom (AlgebraicClosure K) (AlgebraicClosure K)[X]
        (RatFunc (AlgebraicClosure K))) = aeval x := by
      apply Polynomial.algHom_ext
      simp [hψX]
    intro p
    exact congrArg (fun φ' => φ' p) hcomp
  have hL := congrArg ψ hrel
  rw [map_mul, hψg, hψp, hψp] at hL
  rw [hnum, hden] at hL
  simp only [map_add, map_mul, aeval_C, aeval_X] at hL
  refine ⟨a, b, c, d, ?_, hL⟩
  intro hdet
  have hw := lin_ne_zero hx hcd
  by_cases hc : c = 0
  · have hd0 : d ≠ 0 := fun h => hcd ⟨hc, h⟩
    have ha : a = 0 := by
      rw [hc, mul_zero, sub_zero] at hdet
      exact (mul_eq_zero.mp hdet).resolve_right hd0
    apply hx'
    have : x' = ι (b / d) := by
      rw [hc, ha] at hL
      simp only [map_zero, zero_mul, zero_add] at hL
      rw [map_div₀, eq_div_iff ((_root_.map_ne_zero _).mpr hd0), hL]
    rw [this]; exact isAlgebraic_algebraMap _
  · apply hx'
    have : x' = ι (a / c) := by
      have hb : b = a * d / c := by field_simp; linear_combination -hdet
      apply mul_right_cancel₀ hw
      rw [hL, hb]
      simp only [map_div₀, map_mul]
      have : ι c ≠ 0 := (_root_.map_ne_zero _).mpr hc
      field_simp
    rw [this]; exact isAlgebraic_algebraMap _

/-- **Rigidity from (U) and (N).** -/
theorem rigid_of_normal {x y x' y' : L} {h f h' f' : (AlgebraicClosure K)[X]}
    (hP : Pres x y h f) (hP' : Pres x' y' h' f') (hN : IsNormalPres K x y)
    (hN' : IsNormalPres K x⁻¹ (y * x⁻¹ ^ 3)) (h1 : x' ∈ E K x) (h2 : x ∈ E K x') :
    ∃ a b c d : AlgebraicClosure K, a * d - b * c ≠ 0 ∧
      ∃ e : AlgebraicClosure K, e ≠ 0 ∧ ∃ p : (AlgebraicClosure K)[X], p.natDegree ≤ 3 ∧
        x' * (ι c * x + ι d) = ι a * x + ι b ∧
        y' * (ι c * x + ι d) ^ 3 = ι e * y + aeval x p := by
  obtain ⟨a, b, c, d, hdet, hx⟩ := mob_of_mem hP.trans hP'.trans h1 h2
  have hcd : ¬ (c = 0 ∧ d = 0) := by
    rintro ⟨rfl, rfl⟩; exact hdet (by ring)
  have hw := lin_ne_zero hP.trans hcd
  set w := ι c * x + ι d
  have hz : (y' * w ^ 3) ^ 2 + aeval x (homog 3 a b c d h') * (y' * w ^ 3) =
      aeval x (homog 6 a b c d f') := by
    rw [aeval_homog 3 a b c d hP'.deg_h hx, aeval_homog 6 a b c d hP'.deg_f hx]
    linear_combination w ^ 6 * hP'.rel
  obtain ⟨e, p, hp, hzp⟩ := exists_cubic_of_quad hP hN hN' (natDegree_homog_le _ _ _ _ _ _)
    (natDegree_homog_le _ _ _ _ _ _) hz
  refine ⟨a, b, c, d, hdet, e, ?_, p, hp, hx, hzp⟩
  rintro rfl
  apply hP'.not_mem
  have hEE : E K x = E K x' := le_antisymm
    (IntermediateField.adjoin_simple_le_iff.mpr h2) (IntermediateField.adjoin_simple_le_iff.mpr h1)
  have hxE : x ∈ E K x := IntermediateField.mem_adjoin_simple_self _ x
  have hy' : y' = aeval x p / w ^ 3 := by
    rw [eq_div_iff (pow_ne_zero _ hw), hzp]; simp
  rw [hy', ← hEE]
  exact div_mem (aeval_mem_of_mem hxE p)
    (pow_mem (add_mem (mul_mem (IntermediateField.algebraMap_mem _ c) hxE)
      (IntermediateField.algebraMap_mem _ d)) 3)

/-- The inverted presentation `(x⁻¹, y x⁻³)`. -/
theorem pres_inv_zero {x y : L} {h f : (AlgebraicClosure K)[X]} (hP : Pres x y h f) :
    Pres x⁻¹ (y * x⁻¹ ^ 3) (invPoly 3 0 h) (invPoly 6 0 f) ∧
      E₂ K x⁻¹ (y * x⁻¹ ^ 3) = E₂ K x y := by
  have := pres_inv hP 0
  simpa only [map_zero, sub_zero] using this

end Pres

end RamanujanWeil.Arith.Deuring.Geom.G7.Genus2Descent.Rigid
