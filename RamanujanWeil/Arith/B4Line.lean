import RamanujanWeil.Arith.B4Scale
import RamanujanWeil.Arith.B4BPF

/-!
# An invertible module with a section of prescribed divisor (bridge B4, part 6)

On a smooth proper curve over an algebraically closed field, every divisor `D` on the closed
points is the divisor of a regular meromorphic section of some invertible module
(`nonempty_lineWithDivisor`): take a representative of the class `[D]` with any regular
meromorphic section `s₀`, find `f` with `div f = D − div s₀`, and rescale `s₀` by `f`.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace RamanujanWeil.B4

open Stacks.Zeta

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {C : Scheme.{u}} (g : C ⟶ Spec (.of Ω))
  [IsProper g] [Smooth g] [IsCurve Ω g] [IsLocallyNoetherian C]

/-- An invertible module with a regular meromorphic section of divisor `D`. -/
structure LineWithDivisor (D : ClosedPoint C →₀ ℤ) where
  L : C.Modules
  inv : AlgebraicGeometry.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property L
  s : MeromorphicSection C.sheaf L
  hs : IsRegularMeromorphicSection C.sheaf L s
  div : letI := inv; sectionDivisor g L s hs = D

attribute [instance] LineWithDivisor.inv

/-- **Every divisor is the divisor of a section.** -/
theorem nonempty_lineWithDivisor (D : ClosedPoint C →₀ ℤ) : Nonempty (LineWithDivisor g D) := by
  set c := divisorClass g D
  set L : C.Modules := (Stacks.Picard.picardRepresentative C.toRingedSpace c).obj
  have hL : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property L :=
    (Stacks.Picard.picardRepresentative C.toRingedSpace c).property
  have : AlgebraicGeometry.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property L :=
    hL.toAlgebraicGeometry
  obtain ⟨s₀, hs₀⟩ := exists_isRegularMeromorphicSection_of_isIntegral C L
  have hcls : divisorClass g (sectionDivisor g L s₀ hs₀) = c :=
    (divisorClass_sectionDivisor g L s₀ hs₀ hL).trans
      (Stacks.Picard.classOf_picardRepresentative C.toRingedSpace c)
  obtain ⟨f, hf, hfD⟩ := exists_divOf_eq_of_divisorClass_eq_zero g
    (D := D - sectionDivisor g L s₀ hs₀) (by rw [map_sub, hcls, sub_self])
  refine ⟨⟨L, this, scaleSec C L s₀ f, isRegular_scaleSec C L s₀ hs₀ hf, ?_⟩⟩
  ext x
  have := isNormal_of_curve g
  have hgp : (primeDivisorOfClosedPoint g x).genericPoint = x.1 :=
    PrimeDivisor.genericPoint_ofCoheightOne _ _
  have hdvr : IsDiscreteValuationRing (C.presheaf.stalk (primeDivisorOfClosedPoint g x).genericPoint) :=
    Stacks.BombieriStepanov.isDiscreteValuationRing_stalk_of_coheight_eq_one g _
      (PrimeDivisor.coheight_genericPoint _)
  rw [sectionDivisor_apply, ord_scaleSec C L s₀ hs₀ hf, hgp, ← sectionDivisor_apply]
  have h2 := congrArg (fun E : ClosedPoint C →₀ ℤ => E x) hfD
  simp only [divOf_apply, Finsupp.coe_sub, Pi.sub_apply] at h2
  omega

end RamanujanWeil.B4
