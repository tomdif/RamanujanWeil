import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The affine coordinate ring of a nonsingular Weierstrass curve is a Dedekind domain

Over an algebraically closed field `F`, let `W` be a Weierstrass curve all of whose affine points
are nonsingular (for instance an elliptic curve). Then its affine coordinate ring
`F[W] = F[X, Y] / ⟨W(X, Y)⟩` is a Dedekind domain.

This is the first ingredient of `ChartDivisorClass` (`docs/ARITH_DEURING_G7_PICBRIDGE.md` §3):
the restriction `Cl(E_W) → Cl(F[W])` needs the order of vanishing at a chart point to be the
multiplicity of its maximal ideal, and that multiplicity is only defined once `F[W]` is Dedekind.

## Proof
* `F[W]` is a quotient of `F[X][Y]`, hence Noetherian, and free of rank two over `F[X]`, hence
  integral over `F[X]`.
* A nonzero prime `P` meets `F[X]` in a nonzero prime, which is maximal; by going up `P` is maximal.
* `F[W] / P` is a field of finite type over `F`, hence finite (Zariski), hence equal to `F`. So
  `X ≡ x₀` and `Y ≡ y₀` modulo `P`, `W(x₀, y₀) = 0`, and `P = ⟨X - x₀, Y - y₀⟩`.
* In `F[W]`, `(Y - y₀)·A + (X - x₀)·B = 0` with `A(x₀, y₀) = W_Y(x₀, y₀)` and
  `B(x₀, y₀) = W_X(x₀, y₀)`. Nonsingularity makes `A` or `B` a unit at `P`, so the maximal ideal
  of the localization is principal, and a Noetherian local domain that is not a field with a
  principal maximal ideal is a discrete valuation ring.
-/

open Polynomial IsLocalRing
open scoped Polynomial.Bivariate

namespace RamanujanWeil.ChartDedekind

open WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)

/-- `F[W]` is Noetherian: it is a quotient of `F[X][Y]`. -/
instance isNoetherianRing : IsNoetherianRing W.CoordinateRing :=
  isNoetherianRing_of_surjective _ _ (mk W) (AdjoinRoot.mk_surjective)

instance moduleFinite : Module.Finite F[X] W.CoordinateRing :=
  Module.Finite.of_basis (CoordinateRing.basis W)

instance isIntegral : Algebra.IsIntegral F[X] W.CoordinateRing :=
  Algebra.IsIntegral.of_finite _ _

instance finiteType : Algebra.FiniteType F W.CoordinateRing :=
  Algebra.FiniteType.trans (S := F[X]) inferInstance inferInstance

/-- The class of `X` in `F[W]`. -/
noncomputable abbrev xX : W.CoordinateRing := mk W (C X)

/-- The class of `Y` in `F[W]`. -/
noncomputable abbrev yY : W.CoordinateRing := mk W Y

lemma mk_C_C (a : F) : mk W (C (C a)) = algebraMap F W.CoordinateRing a := by
  rw [AdjoinRoot.algebraMap_eq']
  rfl

/-- The defining relation of `F[W]`, written in `F[W]`. -/
lemma relation :
    yY W ^ 2 + (algebraMap F _ W.a₁ * xX W + algebraMap F _ W.a₃) * yY W -
      (xX W ^ 3 + algebraMap F _ W.a₂ * xX W ^ 2 + algebraMap F _ W.a₄ * xX W +
        algebraMap F _ W.a₆) = 0 := by
  have h : mk W W.polynomial = 0 := AdjoinRoot.mk_self
  change mk W (Y ^ 2 + C (C W.a₁ * X + C W.a₃) * Y -
    C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) = 0 at h
  simp only [map_sub, map_add, map_mul, map_pow] at h
  rw [mk_C_C, mk_C_C, mk_C_C, mk_C_C, mk_C_C] at h
  linear_combination h

lemma XClass_eq (x : F) : XClass W x = xX W - algebraMap F _ x := by
  rw [XClass, map_sub, map_sub, mk_C_C]

lemma YClass_eq (y : F) : YClass W (C y) = yY W - algebraMap F _ y := by
  rw [YClass, map_sub, mk_C_C]

variable {W}

/-- `(Y - y₀)·A + (X - x₀)·B = 0` in `F[W]` at a point of the curve. -/
lemma key_identity {x₀ y₀ : F} (h : W.Equation x₀ y₀) :
    YClass W (C y₀) * (yY W + algebraMap F _ y₀ + algebraMap F _ W.a₁ * xX W +
        algebraMap F _ W.a₃) +
      XClass W x₀ * (algebraMap F _ (W.a₁ * y₀) -
        (xX W ^ 2 + xX W * algebraMap F _ x₀ + algebraMap F _ x₀ ^ 2 +
          algebraMap F _ W.a₂ * (xX W + algebraMap F _ x₀) + algebraMap F _ W.a₄)) = 0 := by
  rw [WeierstrassCurve.Affine.equation_iff] at h
  have h' := congrArg (algebraMap F W.CoordinateRing) h
  simp only [map_add, map_mul, map_pow] at h'
  rw [XClass_eq, YClass_eq]
  simp only [map_mul]
  linear_combination relation W - h'

lemma A_sub_mem {x₀ y₀ : F} :
    yY W + algebraMap F _ y₀ + algebraMap F _ W.a₁ * xX W + algebraMap F _ W.a₃ -
        algebraMap F _ (W.polynomialY.evalEval x₀ y₀) ∈ XYIdeal W x₀ (C y₀) := by
  have hx : XClass W x₀ ∈ XYIdeal W x₀ (C y₀) := Ideal.subset_span (by simp)
  have hy : YClass W (C y₀) ∈ XYIdeal W x₀ (C y₀) := Ideal.subset_span (by simp)
  have : yY W + algebraMap F _ y₀ + algebraMap F _ W.a₁ * xX W + algebraMap F _ W.a₃ -
        algebraMap F _ (W.polynomialY.evalEval x₀ y₀) =
      YClass W (C y₀) + algebraMap F _ W.a₁ * XClass W x₀ := by
    rw [evalEval_polynomialY, XClass_eq, YClass_eq]
    simp only [map_add, map_mul, map_ofNat]
    ring
  rw [this]
  exact Ideal.add_mem _ hy (Ideal.mul_mem_left _ _ hx)

lemma B_sub_mem {x₀ y₀ : F} :
    algebraMap F _ (W.a₁ * y₀) -
        (xX W ^ 2 + xX W * algebraMap F _ x₀ + algebraMap F _ x₀ ^ 2 +
          algebraMap F _ W.a₂ * (xX W + algebraMap F _ x₀) + algebraMap F _ W.a₄) -
        algebraMap F _ (W.polynomialX.evalEval x₀ y₀) ∈ XYIdeal W x₀ (C y₀) := by
  have hx : XClass W x₀ ∈ XYIdeal W x₀ (C y₀) := Ideal.subset_span (by simp)
  have : algebraMap F _ (W.a₁ * y₀) -
        (xX W ^ 2 + xX W * algebraMap F _ x₀ + algebraMap F _ x₀ ^ 2 +
          algebraMap F _ W.a₂ * (xX W + algebraMap F _ x₀) + algebraMap F _ W.a₄) -
        algebraMap F _ (W.polynomialX.evalEval x₀ y₀) =
      -(xX W + 2 * algebraMap F _ x₀ + algebraMap F _ W.a₂) * XClass W x₀ := by
    rw [evalEval_polynomialX, XClass_eq]
    simp only [map_add, map_mul, map_sub, map_pow, map_ofNat]
    ring
  rw [this]
  exact Ideal.mul_mem_left _ _ hx

/-- A nonzero scalar does not lie in a proper ideal. -/
lemma algebraMap_not_mem {I : Ideal W.CoordinateRing} (hI : I ≠ ⊤) {t : F} (ht : t ≠ 0) :
    algebraMap F _ t ∉ I := fun hm =>
  hI (Ideal.eq_top_of_isUnit_mem _ hm ((isUnit_iff_ne_zero.2 ht).map _))

/-- An element congruent to a nonzero scalar modulo a proper ideal is not in it. -/
lemma not_mem_of_sub_mem {I : Ideal W.CoordinateRing} (hI : I ≠ ⊤) {a : W.CoordinateRing}
    {t : F} (ht : t ≠ 0) (h : a - algebraMap F _ t ∈ I) : a ∉ I := fun ha =>
  algebraMap_not_mem hI ht (by simpa using I.sub_mem ha h)

lemma XYIdeal_ne_top {x₀ y₀ : F} (h : W.Equation x₀ y₀) : XYIdeal W x₀ (C y₀) ≠ ⊤ := by
  intro htop
  have e := quotientXYIdealEquiv (W' := W) (x := x₀) (y := C y₀) (by
    simpa [WeierstrassCurve.Affine.Equation, Polynomial.evalEval] using h)
  rw [htop] at e
  exact zero_ne_one (e.symm.injective (Subsingleton.elim _ _))

lemma XYIdeal_isMaximal {x₀ y₀ : F} (h : W.Equation x₀ y₀) : (XYIdeal W x₀ (C y₀)).IsMaximal := by
  have e := quotientXYIdealEquiv (W' := W) (x := x₀) (y := C y₀) (by
    simpa [WeierstrassCurve.Affine.Equation, Polynomial.evalEval] using h)
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact e.toMulEquiv.isField (Field.toIsField F)

/-- **Local principality**: at a nonsingular point the localization of `F[W]` is a DVR. -/
theorem isDiscreteValuationRing_localization {x₀ y₀ : F} (h : W.Nonsingular x₀ y₀) :
    haveI := (XYIdeal_isMaximal h.1).isPrime
    IsDiscreteValuationRing (Localization.AtPrime (XYIdeal W x₀ (C y₀))) := by
  have hP := (XYIdeal_isMaximal h.1).isPrime
  set P := XYIdeal W x₀ (C y₀)
  set L := Localization.AtPrime P
  have hPt : P ≠ ⊤ := XYIdeal_ne_top h.1
  have hinj : Function.Injective (algebraMap W.CoordinateRing L) :=
    IsLocalization.injective L P.primeCompl_le_nonZeroDivisors
  have hmax : maximalIdeal L = P.map (algebraMap W.CoordinateRing L) :=
    (Localization.AtPrime.map_eq_maximalIdeal).symm
  have hu0 : algebraMap W.CoordinateRing L (XClass W x₀) ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 (XClass_ne_zero x₀)
  have hnf : ¬IsField L := by
    rw [isField_iff_maximalIdeal_eq, hmax]
    intro hb
    apply hu0
    have : algebraMap W.CoordinateRing L (XClass W x₀) ∈ P.map (algebraMap W.CoordinateRing L) :=
      Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))
    rwa [hb, Ideal.mem_bot] at this
  have key : algebraMap W.CoordinateRing L (YClass W (C y₀)) *
        algebraMap W.CoordinateRing L (yY W + algebraMap F _ y₀ +
          algebraMap F _ W.a₁ * xX W + algebraMap F _ W.a₃) +
      algebraMap W.CoordinateRing L (XClass W x₀) *
        algebraMap W.CoordinateRing L (algebraMap F _ (W.a₁ * y₀) -
          (xX W ^ 2 + xX W * algebraMap F _ x₀ + algebraMap F _ x₀ ^ 2 +
            algebraMap F _ W.a₂ * (xX W + algebraMap F _ x₀) + algebraMap F _ W.a₄)) = 0 := by
    rw [← map_mul, ← map_mul, ← map_add, key_identity h.1, map_zero]
  have hprin : (maximalIdeal L).IsPrincipal := by
    rw [hmax]
    set u := algebraMap W.CoordinateRing L (XClass W x₀)
    set v := algebraMap W.CoordinateRing L (YClass W (C y₀))
    have hspan : P.map (algebraMap W.CoordinateRing L) = Ideal.span {u, v} := by
      simp only [P, XYIdeal, Ideal.map_span, Set.image_pair, u, v]
    rw [hspan]
    set A := algebraMap W.CoordinateRing L (yY W + algebraMap F _ y₀ +
      algebraMap F _ W.a₁ * xX W + algebraMap F _ W.a₃)
    set B := algebraMap W.CoordinateRing L (algebraMap F _ (W.a₁ * y₀) -
        (xX W ^ 2 + xX W * algebraMap F _ x₀ + algebraMap F _ x₀ ^ 2 +
          algebraMap F _ W.a₂ * (xX W + algebraMap F _ x₀) + algebraMap F _ W.a₄))
    rcases h.2 with hX | hY
    · -- `B` is a unit at `P`, so `u ∈ (v)`.
      have hB : IsUnit B := (IsLocalization.AtPrime.isUnit_to_map_iff L P _).2
        (not_mem_of_sub_mem hPt hX B_sub_mem)
      refine ⟨v, le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_mono (by simp))⟩
      rintro z (rfl | rfl)
      · rw [SetLike.mem_coe, Ideal.mem_span_singleton']
        refine ⟨-(A * ↑hB.unit⁻¹), ?_⟩
        have : u * B = -(v * A) := by linear_combination key
        calc -(A * ↑hB.unit⁻¹) * v = -(v * A) * ↑hB.unit⁻¹ := by ring
          _ = u * B * ↑hB.unit⁻¹ := by rw [this]
          _ = u := by rw [mul_assoc, IsUnit.mul_val_inv, mul_one]
      · exact Ideal.mem_span_singleton_self _
    · -- `A` is a unit at `P`, so `v ∈ (u)`.
      have hA : IsUnit A := (IsLocalization.AtPrime.isUnit_to_map_iff L P _).2
        (not_mem_of_sub_mem hPt hY A_sub_mem)
      refine ⟨u, le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_mono (by simp))⟩
      rintro z (rfl | rfl)
      · exact Ideal.mem_span_singleton_self _
      · rw [SetLike.mem_coe, Ideal.mem_span_singleton']
        refine ⟨-(B * ↑hA.unit⁻¹), ?_⟩
        have : v * A = -(u * B) := by linear_combination key
        calc -(B * ↑hA.unit⁻¹) * u = -(u * B) * ↑hA.unit⁻¹ := by ring
          _ = v * A * ↑hA.unit⁻¹ := by rw [this]
          _ = v := by rw [mul_assoc, IsUnit.mul_val_inv, mul_one]
  exact ((IsDiscreteValuationRing.TFAE L hnf).out 1 5).2 hprin

variable [IsAlgClosed F]

/-- **Every nonzero prime of `F[W]` is the ideal of a point of the curve.** -/
theorem exists_eq_XYIdeal {P : Ideal W.CoordinateRing} [hP : P.IsPrime] (hP0 : P ≠ ⊥) :
    ∃ x₀ y₀ : F, W.Equation x₀ y₀ ∧ P = XYIdeal W x₀ (C y₀) := by
  -- `P` is maximal.
  have hc : P.comap (algebraMap F[X] W.CoordinateRing) ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot F[X] hP0
  have : (P.comap (algebraMap F[X] W.CoordinateRing)).IsPrime := Ideal.comap_isPrime _ _
  have hPmax : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap P
    (Ideal.IsPrime.isMaximal inferInstance hc)
  -- The residue field is `F`.
  let _ := Ideal.Quotient.field P
  have : Algebra.FiniteType F (W.CoordinateRing ⧸ P) :=
    Algebra.FiniteType.trans (S := W.CoordinateRing) inferInstance inferInstance
  have : Module.Finite F (W.CoordinateRing ⧸ P) := finite_of_finite_type_of_isJacobsonRing _ _
  have : Algebra.IsIntegral F (W.CoordinateRing ⧸ P) := Algebra.IsIntegral.of_finite _ _
  have hsurj := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := F)
    (K := W.CoordinateRing ⧸ P)).2
  obtain ⟨x₀, hx₀⟩ := hsurj (Ideal.Quotient.mk P (xX W))
  obtain ⟨y₀, hy₀⟩ := hsurj (Ideal.Quotient.mk P (yY W))
  have hxm : XClass W x₀ ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, XClass_eq, map_sub, ← hx₀]
    simp [Ideal.Quotient.mk_algebraMap]
  have hym : YClass W (C y₀) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, YClass_eq, map_sub, ← hy₀]
    simp [Ideal.Quotient.mk_algebraMap]
  have hle : XYIdeal W x₀ (C y₀) ≤ P := Ideal.span_le.2 (by
    rintro z (rfl | rfl)
    · exact hxm
    · exact hym)
  -- The point lies on the curve: reduce the relation modulo `P`.
  have heq : W.Equation x₀ y₀ := by
    rw [WeierstrassCurve.Affine.equation_iff]
    have hr := congrArg (Ideal.Quotient.mk P) (relation W)
    simp only [map_sub, map_add, map_mul, map_pow, map_zero, Ideal.Quotient.mk_algebraMap] at hr
    rw [← hx₀, ← hy₀] at hr
    apply (algebraMap F (W.CoordinateRing ⧸ P)).injective
    simp only [map_add, map_mul, map_pow]
    linear_combination hr
  exact ⟨x₀, y₀, heq, ((XYIdeal_isMaximal heq).eq_of_le hP.ne_top hle).symm⟩

/-- **The coordinate ring of a Weierstrass curve with only nonsingular affine points, over an
algebraically closed field, is a Dedekind domain.** -/
theorem isDedekindDomain (hns : ∀ x y : F, W.Equation x y → W.Nonsingular x y) :
    IsDedekindDomain W.CoordinateRing := by
  rw [isDedekindDomain_iff_isDiscreteValuationRing_atPrime]
  refine ⟨inferInstance, fun P hP0 hP => ?_⟩
  obtain ⟨x₀, y₀, heq, rfl⟩ := exists_eq_XYIdeal hP0
  exact isDiscreteValuationRing_localization (hns x₀ y₀ heq)

/-- For an elliptic curve every affine point of the equation is nonsingular. -/
theorem isDedekindDomain_of_isElliptic [W.IsElliptic] : IsDedekindDomain W.CoordinateRing :=
  isDedekindDomain fun x y h => (WeierstrassCurve.Affine.equation_iff_nonsingular).1 h

end RamanujanWeil.ChartDedekind
