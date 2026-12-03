import RamanujanWeil.Arith.ChartOrder
import Mathlib.AlgebraicGeometry.OrderOfVanishing

/-!
# Order of vanishing on `Spec R` for a Dedekind domain `R`

At a closed point `x` of `Spec R` with nonzero prime `𝔭 = x.asIdeal`, Mathlib's scheme-theoretic
order of vanishing (`Scheme.ordHom`, read on the stalk) of a global function `a ∈ R` is the
exponent of `𝔭` in the factorization of `(a)`, i.e. `(𝔭.intValuation a)⁻¹` in `ℤᵐ⁰`.

This is the scheme-theoretic half of item 3 of `ChartDivisorClass`
(`docs/ARITH_DEURING_G7_CHARTDEDEKIND.md`): the stalk is moved to `Localization.AtPrime 𝔭` by
`Spec.stalkIso` and `ChartOrder.ord_ringEquiv`, and `ChartOrder.intValuation_localization`
finishes.
-/

open AlgebraicGeometry CategoryTheory IsDedekindDomain Order

universe u

namespace RamanujanWeil.ChartOrder

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- The height-one prime of a point of `Spec R` with nonzero prime. -/
def toHeightOne (x : Spec (.of R)) (hx : x.asIdeal ≠ ⊥) : HeightOneSpectrum R :=
  ⟨x.asIdeal, x.2, hx⟩

/-- **Order of vanishing of a global function at a closed point of `Spec R`.** -/
theorem ordHom_spec_global [Nonempty (⊤ : (Spec (.of R)).Opens)] (x : Spec (.of R))
    (hx : x.asIdeal ≠ ⊥) (hcoh : coheight x = 1) (a : R) (ha : a ≠ 0) :
    (Spec (.of R)).ordHom x hcoh
        ((Spec (.of R)).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R)).inv a)) =
      ((toHeightOne x hx).intValuation a)⁻¹ := by
  have : x.asIdeal.IsPrime := x.2
  set v := toHeightOne x hx
  have : IsDiscreteValuationRing (Localization.AtPrime x.asIdeal) := isDVR_localization v
  have : Ring.KrullDimLE 1 ((Spec (.of R)).presheaf.stalk x) :=
    AlgebraicGeometry.krullDimLE_of_coheight_le hcoh.le
  -- the stalk element of `a`
  set e : Localization.AtPrime x.asIdeal ≃+* (Spec (.of R)).presheaf.stalk x :=
    (Spec.stalkIso (.of R) x).commRingCatIsoToRingEquiv.symm with he
  have hs : (Spec (.of R)).presheaf.germ ⊤ x trivial ((Scheme.ΓSpecIso (.of R)).inv a) =
      e (algebraMap R (Localization.AtPrime x.asIdeal) a) := by
    have h := ConcreteCategory.congr_hom (Spec.algebraMap_stalkIso_inv (R := .of R) x) a
    exact h.symm
  have hinj : Function.Injective (algebraMap R (Localization.AtPrime x.asIdeal)) :=
    IsLocalization.injective _ x.asIdeal.primeCompl_le_nonZeroDivisors
  have ha' : algebraMap R (Localization.AtPrime x.asIdeal) a ≠ 0 := (map_ne_zero_iff _ hinj).2 ha
  have hea : e (algebraMap R (Localization.AtPrime x.asIdeal) a) ≠ 0 :=
    (map_ne_zero_iff _ e.injective).2 ha'
  haveI : IsDomain ((Spec (.of R)).presheaf.stalk x) := e.symm.injective.isDomain
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := Spec (.of R)) (U := ⊤) (x := x) trivial, hs]
  unfold Scheme.ordHom
  rw [Ring.ordFrac_eq_ord _ hea,
    Ring.ordMonoidWithZeroHom_eq_ord (mem_nonZeroDivisors_of_ne_zero hea),
    ord_ringEquiv e, ← Ring.ordMonoidWithZeroHom_eq_ord (mem_nonZeroDivisors_of_ne_zero ha'),
    Ring.ordMonoidWithZeroHom_eq_intValuation (mem_nonZeroDivisors_of_ne_zero ha')]
  exact congrArg (·⁻¹) (intValuation_localization v a ha)

/-- **Order of vanishing is preserved by open immersions** (on germs of sections). If
`f : Y ⟶ X` is an open immersion of integral locally Noetherian schemes, `y ∈ Y` has
codimension one on both sides and the stalk of `Y` at `y` is a DVR, then for `s ∈ Γ(X, V)` with
`f y ∈ V` the order of `s` at `f y` equals the order of `f^* s` at `y`. -/
theorem ordHom_germ_of_isOpenImmersion {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (f : Y ⟶ X) [IsOpenImmersion f] (y : Y)
    (hy : coheight y = 1) (hfy : coheight (f y) = 1)
    [IsDiscreteValuationRing (Y.presheaf.stalk y)]
    (V : X.Opens) [Nonempty V] (hV : f y ∈ V) [Nonempty (f ⁻¹ᵁ V)] (s : Γ(X, V)) :
    X.ordHom (f y) hfy (X.germToFunctionField V s) =
      Y.ordHom y hy (Y.germToFunctionField (f ⁻¹ᵁ V) (f.app V s)) := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk (f y)) :=
    AlgebraicGeometry.krullDimLE_of_coheight_le hfy.le
  have : Ring.KrullDimLE 1 (Y.presheaf.stalk y) :=
    AlgebraicGeometry.krullDimLE_of_coheight_le hy.le
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := X) (U := V) (x := f y) hV,
    ← Scheme.algebraMap_germ_eq_germToFunctionField (X := Y) (U := f ⁻¹ᵁ V) (x := y) hV]
  set a := X.presheaf.germ V (f y) hV s
  have hb : Y.presheaf.germ (f ⁻¹ᵁ V) y hV (f.app V s) = f.stalkMap y a :=
    (Scheme.Hom.germ_stalkMap_apply f V y hV s).symm
  rw [hb]
  set e : Y.presheaf.stalk y ≃+* X.presheaf.stalk (f y) :=
    (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv.symm
  have hea : e (f.stalkMap y a) = a := (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv.symm_apply_apply a
  unfold Scheme.ordHom
  by_cases ha : a = 0
  · rw [ha, map_zero, map_zero, map_zero, map_zero, map_zero]
  have hb0 : f.stalkMap y a ≠ 0 := fun h => ha (by rw [← hea, h, map_zero])
  rw [Ring.ordFrac_eq_ord _ ha, Ring.ordFrac_eq_ord _ hb0,
    Ring.ordMonoidWithZeroHom_eq_ord (mem_nonZeroDivisors_of_ne_zero ha),
    Ring.ordMonoidWithZeroHom_eq_ord (mem_nonZeroDivisors_of_ne_zero hb0)]
  congr 1
  calc Ring.ord (X.presheaf.stalk (f y)) a = Ring.ord (X.presheaf.stalk (f y)) (e (f.stalkMap y a)) := by
        rw [hea]
    _ = Ring.ord (Y.presheaf.stalk y) (f.stalkMap y a) := ord_ringEquiv e _

end RamanujanWeil.ChartOrder
