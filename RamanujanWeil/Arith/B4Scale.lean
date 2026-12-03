import RamanujanWeil.Arith.B4Restrict
import StacksFrontier.AlgebraicGeometry.CurveLocalRing.LocalPrincipality
import StacksFrontier.AlgebraicGeometry.InvertiblePullbackFlat.GenericStalkGenerator

/-!
# Rescaling a meromorphic section by a rational function (bridge B4, part 4)

For a regular meromorphic section `s` of an invertible `L` (generic value `v`) and `f ≠ 0`, the
meromorphic section `f · s` with generic value `f v` is regular, and its order of vanishing along
a prime divisor is `ord f + ord s` (`ord_scaleSec`).
-/

universe u

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

namespace RamanujanWeil.B4

open Stacks.Zeta Stacks.AlgebraicGeometry.ReflexiveModules

variable (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] (L : X.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  (s : MeromorphicSection X.sheaf L) (hs : IsRegularMeromorphicSection X.sheaf L s)

attribute [local instance] isQuasicoherent_of_isInvertible

/-- The rescaled section `f · s`. -/
def scaleSec (f : X.functionField) : MeromorphicSection X.sheaf L :=
  meromorphicSectionOfGenericStalk X L (f • genericValue X L s)

lemma genericValue_scaleSec (f : X.functionField) :
    genericValue X L (scaleSec X L s f) = f • genericValue X L s :=
  meromorphicGenericValue_eq X L _ _
    (meromorphicSectionSheafIsoConstant_meromorphicSectionOfGenericStalk X L _)

include hs in
lemma isRegular_scaleSec {f : X.functionField} (hf : f ≠ 0) :
    IsRegularMeromorphicSection X.sheaf L (scaleSec X L s f) := by
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L := ‹_›
  refine isRegularMeromorphicSection_of_span_eq_top_genericPoint X L ?_
  have h := span_singleton_meromorphicGenericValue_eq_top X L s hs
  rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 f hf)]
  exact h

/-- **Order of a rescaled section.** -/
theorem ord_scaleSec {f : X.functionField} (hf : f ≠ 0) (Z : PrimeDivisor X)
    [hdvr : IsDiscreteValuationRing (X.presheaf.stalk Z.genericPoint)] :
    orderOfVanishingMeromorphic X L (scaleSec X L s f) (isRegular_scaleSec X L s hs hf) Z =
      X.ord f Z.genericPoint + orderOfVanishingMeromorphic X L s hs Z := by
  set o' := orderOfVanishingMeromorphic X L (scaleSec X L s f) (isRegular_scaleSec X L s hs hf) Z
  set o := orderOfVanishingMeromorphic X L s hs Z
  set e := X.ord f Z.genericPoint
  have key : ∀ a : X.functionField, a ≠ 0 →
      (0 ≤ X.ord a Z.genericPoint + o' ↔ 0 ≤ X.ord a Z.genericPoint + e + o) := by
    intro a ha
    rw [← mem_range_stalkSpecializes_iff X L (scaleSec X L s f) (isRegular_scaleSec X L s hs hf) Z ha,
      genericValue_scaleSec, smul_smul,
      mem_range_stalkSpecializes_iff X L s hs Z (mul_ne_zero ha hf), Scheme.ord_mul ha hf]
  obtain ⟨g, hg0, hg1⟩ := Scheme.exists_ord_eq_one_of_isDiscreteValuationRing
    (PrimeDivisor.coheight_genericPoint Z) hdvr
  have hzpow : ∀ n : ℤ, X.ord (g ^ n) Z.genericPoint = n := by
    intro n
    have hmul : ∀ m : ℕ, X.ord (g ^ m) Z.genericPoint = m := by
      intro m
      induction m with
      | zero => simp [Stacks.BombieriStepanov.scheme_ord_one]
      | succ m ih =>
        rw [pow_succ, Scheme.ord_mul (pow_ne_zero _ hg0) hg0, ih, hg1]
        push_cast; ring
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast, hmul]
    · have := Scheme.ord_mul (x := Z.genericPoint) (zpow_ne_zero (-(m : ℤ)) hg0)
        (pow_ne_zero m hg0)
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hg0),
        Stacks.BombieriStepanov.scheme_ord_one, hmul] at this
      rw [zpow_neg, zpow_natCast]
      omega
  have h1 := (key (g ^ (-o')) (zpow_ne_zero _ hg0)).1 (by rw [hzpow]; omega)
  have h2 := (key (g ^ (-(e + o))) (zpow_ne_zero _ hg0)).2 (by rw [hzpow]; omega)
  rw [hzpow] at h1 h2
  omega

end RamanujanWeil.B4
