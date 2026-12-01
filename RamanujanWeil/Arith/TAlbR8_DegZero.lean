import StacksFrontier.AlgebraicGeometry.Picard.DegreeAtLeastGenus
import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClass
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeIdealSheaf
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeRegular
import StacksFrontier.AlgebraicGeometry.Variety.Curve.DivisorDegree

/-!
# A degree-zero invertible sheaf with a nonzero section on an integral proper curve is trivial

Piece of gap G2 of leaf A10 (`TAlbR8_A10`). The zero scheme `Z` of the section is an effective
Cartier divisor, finite over `k` of rank `dim_k Γ(Z, 𝒪_Z) = deg L = 0`, hence empty; so the
ideal of `Z` is `⊤` and `L ≅ 𝒪_X(Z) = 𝒪_X(∅) ≅ 𝒪_X`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace RamanujanWeil.Arith.TAlbR8

/-- An ideal sheaf whose closed subscheme is affine with zero ring of global sections is `⊤`. -/
theorem idealSheafData_eq_top_of_subsingleton {X : Scheme.{u}} (D : X.IdealSheafData)
    [IsAffine D.subscheme] (h : Subsingleton Γ(D.subscheme, ⊤)) : D = ⊤ := by
  haveI : IsEmpty (Spec Γ(D.subscheme, ⊤)) :=
    inferInstanceAs (IsEmpty (PrimeSpectrum Γ(D.subscheme, ⊤)))
  haveI : IsEmpty D.subscheme := Function.isEmpty (D.subscheme.isoSpec.hom : D.subscheme → _)
  rw [← Scheme.IdealSheafData.support_eq_bot_iff]
  ext x
  simp only [TopologicalSpace.Closeds.coe_bot, Set.mem_empty_iff_false, iff_false]
  intro hx
  rw [← Scheme.IdealSheafData.range_subschemeι] at hx
  obtain ⟨y, -⟩ := hx
  exact IsEmpty.false y

/-- **A degree-zero invertible sheaf with a nonzero global section on an integral proper curve
over a field is trivial.** -/
theorem nonempty_iso_unit_of_invertibleCurveDegree_eq_zero (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (hdim : topologicalKrullDim X ≤ 1)
    [IsIntegral X] (L : X.Modules)
    [hL : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (hs : s.eval (op ⊤) ≠ 0) (hdeg : @invertibleCurveDegree k _ X f _ hdim L hL = 0) :
    Nonempty (L ≅ _root_.SheafOfModules.unit (structureSheafRing
      X.toRingedSpace)) := by
  have hcart : Stacks.Divisors.IsEffectiveCartierDivisor (zeroScheme X L (s.eval (op ⊤))) :=
    isEffectiveCartierDivisor_zeroScheme_of_ne_zero L (s.eval (op ⊤)) hs
  have e := invertibleSheafIsoZeroSchemeOfIsRegularSection L s
    ((isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L s).1 hcart)
  obtain ⟨D, hD⟩ : ∃ D, zeroScheme X L (s.eval (op ⊤)) = D := ⟨_, rfl⟩
  rw [hD] at e hcart
  letI : Algebra k Γ(D.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (D.subschemeι ≫ f).appTop).hom.toAlgebra
  have hfin := invertibleCurveDegree_eq_finrank_globalSections_zeroScheme k f hdim L s hs D hD
  rw [hdeg] at hfin
  haveI : IsFinite (D.subschemeι ≫ f) := isFinite_divisorSubscheme k f hdim D
  haveI : Module.Finite k Γ(D.subscheme, ⊤) := finite_globalSections (D.subschemeι ≫ f)
  haveI : IsAffine D.subscheme := isAffine_of_isAffineHom (D.subschemeι ≫ f)
  have htop : D = ⊤ := idealSheafData_eq_top_of_subsingleton D
    (Module.finrank_zero_iff.1 (by exact_mod_cast hfin.symm))
  subst htop
  exact ⟨e ≪≫ Stacks.Divisors.invertibleSheafTopIsoUnit⟩

end RamanujanWeil.Arith.TAlbR8
