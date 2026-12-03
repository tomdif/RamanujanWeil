import RamanujanWeil.Arith.PoleBoundScheme
import StacksFrontier.AlgebraicGeometry.Curves.ZetaFunction.TwistedFrobeniusFixedPoints
import StacksFrontier.AlgebraicGeometry.Curves.ZetaFunction.LinearSystem

/-!
# The pole bound on a proper curve

Let `C` be a proper smooth curve over `Ω` with function field `F`, and `t ∈ F` transcendental over
`Ω` with `[F : Ω(t)]` finite. Then for any finite set `S` of closed points at which `t` has
positive order,

    Σ_{P ∈ S} ord_P(t) ≤ [F : Ω(t)]                (`sum_ord_le_finrank`),

i.e. `deg (t)_0 ≤ [F : Ω(t)]`. The local rings at distinct closed points are distinct valuation
subrings of `F` (Stacks' `eq_of_forall_algebraMap_iff`, by separatedness), so this is
`PoleBound.sum_multiplicity_le_finrank` read through `PoleBound.ord_eq_multiplicity`.
-/

universe u

open AlgebraicGeometry IsLocalRing Order IntermediateField
open Stacks.Adeles.GlobalFunctionField Stacks.BombieriStepanov Stacks.Zeta

namespace RamanujanWeil.PoleBound

variable {Ω : Type u} [Field Ω] {C : Scheme.{u}} (g : C ⟶ Spec (.of Ω))
  [IsProper g] [Smooth g] [IsCurve Ω g] [IsLocallyNoetherian C]

include g in
lemma coheight_closedPoint (P : ClosedPoint C) : coheight P.1 = 1 :=
  AlgebraicGeometry.IsCurve.coheight_eq_one g (ne_genericPoint_of_isClosed g P.2)

/-- The local ring at a closed point, as a valuation subring of the function field. -/
noncomputable def placeRing (P : ClosedPoint C) : ValuationSubring C.functionField :=
  haveI := dvr_closedPoint g P
  stalkValuationSubring P.1

lemma mem_placeRing_iff (P : ClosedPoint C) (f : C.functionField) :
    f ∈ placeRing g P ↔ ∃ a : C.presheaf.stalk P.1, algebraMap _ C.functionField a = f := Iff.rfl

/-- Distinct closed points have distinct local rings. -/
lemma placeRing_injective : Function.Injective (placeRing g) := by
  intro P P' h
  haveI := dvr_closedPoint g P
  haveI := dvr_closedPoint g P'
  refine Subtype.ext (eq_of_forall_algebraMap_iff g fun f => ?_)
  rw [← mem_placeRing_iff g P, ← mem_placeRing_iff g P', h]

variable [Algebra Ω C.functionField] {t : C.functionField} [FiniteDimensional Ω⟮t⟯ C.functionField]

/-- **The pole bound on a curve**: `Σ_{P ∈ S} ord_P(t) ≤ [F : Ω(t)]` over closed points where `t`
has positive order. -/
theorem sum_ord_le_finrank (ht : Transcendental Ω t)
    (hΩ : ∀ (P : ClosedPoint C) (c : Ω), algebraMap Ω C.functionField c ∈ placeRing g P)
    (S : Finset (ClosedPoint C)) (hS : ∀ P ∈ S, 0 < C.ord t P.1) :
    ∑ P ∈ S, C.ord t P.1 ≤ (Module.finrank Ω⟮t⟯ C.functionField : ℤ) := by
  have hdvr := fun P : ClosedPoint C => dvr_closedPoint g P
  have htV : ∀ P ∈ S, t ∈ placeRing g P := fun P hP => by
    haveI := hdvr P
    exact mem_stalkValuationSubring_of_ord_nonneg (coheight_closedPoint g P) (hS P hP).le
  have hnu : ∀ P (hP : P ∈ S), (⟨t, htV P hP⟩ : placeRing g P) ∈ maximalIdeal (placeRing g P) :=
    fun P hP => by
      haveI := hdvr P
      exact mem_maximalIdeal_of_ord_pos (coheight_closedPoint g P) (hS P hP)
  have hVtop : ∀ P ∈ S, placeRing g P ≠ ⊤ := fun P hP => by
    haveI := hdvr P
    exact stalkValuationSubring_ne_top (coheight_closedPoint g P) (hS P hP)
  have key := sum_multiplicity_le_finrank ht S (placeRing g)
    (fun P _ Q _ h => placeRing_injective g h) (fun P _ => hΩ P) htV hnu hVtop
  calc ∑ P ∈ S, C.ord t P.1 = ∑ P ∈ S.attach, C.ord t P.1.1 := (Finset.sum_attach _ _).symm
    _ = ∑ P ∈ S.attach, ((multiplicity (primeBelow (placeRing g P.1)
          (intClosure_le (placeRing g P.1) (hΩ P.1) (htV P.1 P.2)))
          (Ideal.span {tB Ω t}) : ℕ) : ℤ) := by
        refine Finset.sum_congr rfl fun P _ => ?_
        haveI := hdvr P.1
        exact ord_eq_multiplicity (coheight_closedPoint g P.1) ht (hΩ P.1) (hS P.1 P.2)
    _ ≤ _ := by exact_mod_cast key

end RamanujanWeil.PoleBound
