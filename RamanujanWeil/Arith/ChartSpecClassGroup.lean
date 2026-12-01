import RamanujanWeil.Arith.ChartClassGroup
import RamanujanWeil.Arith.ChartOrderScheme
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.MultiplicativeGroupDivisorClass

/-!
# Closed points of `Spec R` and the order of vanishing of global functions

`R` is a Dedekind domain. A closed point `x` of `Spec R` (with `R` not a field) has a nonzero
maximal ideal, codimension one, and the scheme order of vanishing of a global function `a` at
`x` is the exponent of `x` in `(a)`.

This feeds the assembly of `ChartDivisorClass` (`docs/ARITH_DEURING_G7_CHARTDEDEKIND.md`).
-/

universe u

open AlgebraicGeometry CategoryTheory IsDedekindDomain Order

namespace RamanujanWeil.ChartClassGroup

variable {R : Type u} [CommRing R] [IsDedekindDomain R]

/-- A closed point of `Spec R` has a maximal ideal. -/
lemma isMaximal_of_isClosed (x : Spec (.of R)) (hx : IsClosed ({x} : Set (Spec (.of R)))) :
    x.asIdeal.IsMaximal :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).1 hx

/-- If `R` is not a field, a maximal ideal of `R` is nonzero. -/
lemma ne_bot_of_isClosed (hR : ¬ IsField R) (x : Spec (.of R))
    (hx : IsClosed ({x} : Set (Spec (.of R)))) : x.asIdeal ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField (isMaximal_of_isClosed x hx) hR

/-- **A nonzero prime of a Dedekind domain has height one**, so its point has coheight one. -/
lemma coheight_eq_one (x : Spec (.of R)) (hx : x.asIdeal ≠ ⊥) : coheight x = 1 := by
  have : x.asIdeal.IsPrime := x.2
  have : IsDiscreteValuationRing (Localization.AtPrime x.asIdeal) :=
    ChartOrder.isDVR_localization (ChartOrder.toHeightOne x hx)
  rw [← AlgebraicGeometry.idealHeight_eq_coheight]
  have h := IsLocalization.AtPrime.ringKrullDim_eq_height x.asIdeal (Localization.AtPrime x.asIdeal)
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at h
  exact_mod_cast h.symm

/-- **The order of vanishing of a global function at a nonzero prime is its exponent.** -/
theorem ord_spec_eq_cnt [Nonempty (⊤ : (Spec (.of R)).Opens)] (x : Spec (.of R))
    (hx : x.asIdeal ≠ ⊥) (a : R) (ha : a ≠ 0) :
    (Spec (.of R)).ord ((Spec (.of R)).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R)).inv a)) x =
      (cnt (ChartOrder.toHeightOne x hx) (Ideal.span {a}) : ℤ) := by
  have hcoh := coheight_eq_one x hx
  have hne : (Spec (.of R)).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R)).inv a) ≠ 0 := by
    intro h0
    apply ha
    have h1 := (Spec (.of R)).germToFunctionField_injective ⊤ (h0.trans (map_zero _).symm)
    simpa using congrArg (Scheme.ΓSpecIso (.of R)).hom h1
  rw [Scheme.ord_eq_iff hcoh hne, ChartOrder.ordHom_spec_global x hx hcoh a ha,
    HeightOneSpectrum.intValuation_if_neg _ ha]
  simp [cnt]
  rfl

section ClassMap

open Stacks.EtaleCohomology

variable (hR : ¬ IsField R)

/-- The height-one prime of a closed point of `Spec R`. -/
def toHO (x : closedPoints (Spec (.of R))) : HeightOneSpectrum R :=
  ChartOrder.toHeightOne x.1 (ne_bot_of_isClosed hR x.1 x.2)

lemma toHO_injective : Function.Injective (toHO (R := R) hR) := by
  intro x y h
  apply Subtype.ext
  apply PrimeSpectrum.ext
  exact congrArg HeightOneSpectrum.asIdeal h

/-- The closed point of a height-one prime. -/
def ofHO (v : HeightOneSpectrum R) : closedPoints (Spec (.of R)) :=
  ⟨⟨v.asIdeal, v.isPrime⟩, (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 v.isMaximal⟩

lemma toHO_ofHO (v : HeightOneSpectrum R) : toHO hR (ofHO v) = v := rfl

/-- Divisors on the closed points of `Spec R` to the ideal class group. -/
noncomputable def dvMap : (closedPoints (Spec (.of R)) →₀ ℤ) →+ Additive (ClassGroup R) :=
  divClass.comp (Finsupp.mapDomain.addMonoidHom (toHO hR))

/-- The germ of a nonzero global function as a unit of the function field. -/
noncomputable def germUnit [Nonempty (⊤ : (Spec (.of R)).Opens)] (a : R) (ha : a ≠ 0) :
    (Spec (.of R)).functionFieldˣ :=
  Units.mk0 ((Spec (.of R)).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R)).inv a)) (by
    intro h0
    apply ha
    have h1 := (Spec (.of R)).germToFunctionField_injective ⊤ (h0.trans (map_zero _).symm)
    simpa using congrArg (Scheme.ΓSpecIso (.of R)).hom h1)

/-- **The divisor of a global function maps to the divisor of the principal ideal.** -/
theorem mapDomain_div_germUnit [Nonempty (⊤ : (Spec (.of R)).Opens)] (a : R) (ha : a ≠ 0)
    (hspan : Ideal.span {a} ≠ 0) :
    Finsupp.mapDomain (toHO hR) (closedPointDivisorOfUnit (Spec (.of R))
        (Additive.ofMul (germUnit a ha))) = divOfIdeal (Ideal.span {a}) hspan := by
  ext v
  rw [← toHO_ofHO hR v, Finsupp.mapDomain_apply (toHO_injective hR),
    closedPointDivisorOfUnit_apply]
  simp only [toMul_ofMul, germUnit, Units.val_mk0]
  rw [ord_spec_eq_cnt (ofHO v).1 (ne_bot_of_isClosed hR _ (ofHO v).2) a ha]
  simp [divOfIdeal, toHO]

/-- **Principal divisors of global functions have trivial class.** -/
theorem dvMap_germUnit [Nonempty (⊤ : (Spec (.of R)).Opens)] (a : R) (ha : a ≠ 0) :
    dvMap hR (closedPointDivisorOfUnit (Spec (.of R)) (Additive.ofMul (germUnit a ha))) = 0 := by
  have hspan : Ideal.span {a} ≠ 0 := by
    rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  rw [dvMap, AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply,
    mapDomain_div_germUnit hR a ha hspan, divClass_divOfIdeal_span]

/-- **Every principal divisor on `Spec R` has trivial class.** -/
theorem dvMap_closedPointDivisorOfUnit [Nonempty (⊤ : (Spec (.of R)).Opens)]
    (f : Additive (Spec (.of R)).functionFieldˣ) :
    dvMap hR (closedPointDivisorOfUnit (Spec (.of R)) f) = 0 := by
  have := functionField_isFractionRing_of_isAffineOpen (Spec (.of R)) ⊤ (isAffineOpen_top _)
  obtain ⟨a', b', hb', hab⟩ := IsFractionRing.div_surjective (A := Γ(Spec (.of R), ⊤))
    ((Additive.toMul f : (Spec (.of R)).functionFieldˣ) : (Spec (.of R)).functionField)
  set a := (Scheme.ΓSpecIso (.of R)).hom a'
  set b := (Scheme.ΓSpecIso (.of R)).hom b'
  have ha' : a' = (Scheme.ΓSpecIso (.of R)).inv a := by simp [a]
  have hb'' : b' = (Scheme.ΓSpecIso (.of R)).inv b := by simp [b]
  have hb0' : b' ≠ 0 := nonZeroDivisors.ne_zero hb'
  have hb0 : b ≠ 0 := by
    intro h; apply hb0'; rw [hb'', h, map_zero]
  have ha0 : a ≠ 0 := by
    intro h
    have : algebraMap Γ(Spec (.of R), ⊤) (Spec (.of R)).functionField a' = 0 := by
      rw [ha', h, map_zero, map_zero]
    rw [this, zero_div] at hab
    exact (Additive.toMul f).ne_zero hab.symm
  -- `f * germ b = germ a` in units
  have hunit : Additive.toMul f * germUnit b hb0 = germUnit a ha0 := by
    apply Units.ext
    simp only [Units.val_mul, germUnit, Units.val_mk0]
    rw [← hab, ← ha', ← hb'']
    change algebraMap _ _ a' / algebraMap _ _ b' * algebraMap _ _ b' = algebraMap _ _ a'
    rw [div_mul_cancel₀]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hb0'
  have hf : f = Additive.ofMul (germUnit a ha0) - Additive.ofMul (germUnit b hb0) := by
    rw [eq_sub_iff_add_eq, ← hunit]
    rfl
  rw [hf, map_sub, map_sub, dvMap_germUnit, dvMap_germUnit, sub_zero]

/-- **The class map `Cl(Spec R) → Cl(R)`.** -/
noncomputable def specClassMap [Nonempty (⊤ : (Spec (.of R)).Opens)] :
    closedPointClassGroup (Spec (.of R)) →+ Additive (ClassGroup R) :=
  QuotientAddGroup.lift _ (dvMap hR) (by
    rintro _ ⟨f, rfl⟩
    exact dvMap_closedPointDivisorOfUnit hR f)

lemma specClassMap_single [Nonempty (⊤ : (Spec (.of R)).Opens)] (x : closedPoints (Spec (.of R))) :
    specClassMap hR (QuotientAddGroup.mk (Finsupp.single x 1)) =
      Additive.ofMul (cls (toHO hR x)) := by
  simp [specClassMap, dvMap]

end ClassMap

end RamanujanWeil.ChartClassGroup
