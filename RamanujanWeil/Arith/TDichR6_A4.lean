import RamanujanWeil.Arith.TDichR5_A3
import RamanujanWeil.Arith.TDichR5_A1full
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIdealSequence
import StacksFrontier.AlgebraicGeometry.EulerCharVanishing.Basic
import StacksFrontier.AlgebraicGeometry.ClosedImmersionEuler.Basic
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CurveSection
import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper

/-!
# Leaf A4 (dichotomy) — `χ(𝒪_D) = −D²/2` for `D = Z(s)` on an abelian surface

Let `M` be invertible on an abelian surface `B` and `s` a regular global section of `M`, with
zero scheme `i : D = Z(s) ⟶ B`. The ideal sequence of a regular section ([Stacks, Tag 0C6K],
`AlgebraicGeometry.shortExact_zeroScheme_ideal_of_tensorIsoUnit`, applied with the evaluation
pairing `M^∨ ⊗ M ≅ 𝒪_B`)

`0 ⟶ M^∨ ⟶ 𝒪_B ⟶ i_* 𝒪_D ⟶ 0`

and additivity of `χ` ([Stacks, Tag 08AA]) give `χ(𝒪_B) = χ(M^∨) + χ(i_*𝒪_D)`; cohomology is
unchanged by `i_*` ([Stacks, Tag 089W]), so `χ(i_*𝒪_D) = χ(D, 𝒪_D)`. Leaf A2 gives
`χ(M^∨) = χ(M)` and leaf A3 gives `2(χ(M) − χ(𝒪_B)) = M·M`; hence `2 χ(𝒪_D) = −M·M`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open Stacks.Groupoids

universe u

noncomputable section

attribute [local instance] AlgebraicGeometry.schemeModulesMonoidal

namespace RamanujanWeil.Arith.TDichR6

section General

/-- The two spellings of invertibility (`X.presheaf` and `X.sheaf.obj`) agree. -/
instance isInvertible_sheafObj {X : Scheme.{u}} (M : X.Modules)
    [h : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] :
    SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M := h

variable (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p]

/-- **Additivity along the ideal sequence of a regular section.** On `X` proper over `k`, for
`L` invertible with regular section `s`, and `D` invertible with `D ⊗ L ≅ 𝒪_X`:
`χ(𝒪_X) = χ(D) + χ(Z(s), 𝒪_{Z(s)})`. -/
theorem chi_unit_eq_add_chi_zeroScheme (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (s : L.sections)
    (hs : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s) (D : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 D]
    (θ : D ⊗ L ≅ SheafOfModules.unit X.ringCatSheaf) :
    @eulerCharacteristic k _ X p _ (SheafOfModules.unit X.ringCatSheaf)
        (Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k p) =
      @eulerCharacteristic k _ X p _ D (SheafOfModules.isCoherent_of_isInvertible k p _) +
      @eulerCharacteristic k _ _ ((zeroScheme X L (s.eval (op ⊤))).subschemeι ≫ p) _
        (SheafOfModules.unit (zeroScheme X L (s.eval (op ⊤))).subscheme.ringCatSheaf)
        (Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k
          ((zeroScheme X L (s.eval (op ⊤))).subschemeι ≫ p)) := by
  obtain ⟨h, hse⟩ := shortExact_zeroScheme_ideal_of_tensorIsoUnit X L s hs D θ
  have : IsLocallyNoetherian X :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isLocallyNoetherian_of_isProper_over_field k p
  have hD : D.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k p _
  have hO : (SheafOfModules.unit X.ringCatSheaf : X.Modules).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k p
  have hP := isCoherent_pushforward_unit (zeroScheme X L (s.eval (op ⊤))).subschemeι
  have hadd := eulerCharacteristic_add_of_shortExact_of_finiteDimensional k p hse
    (fun n => finiteDimensional_cohomologyOverField_of_isProper k p _ n)
    (fun n => finiteDimensional_cohomologyOverField_of_isProper k p _ n)
  have hpush := eulerCharacteristic_pushforward_of_isClosedImmersion k
    (zeroScheme X L (s.eval (op ⊤))).subschemeι p
    (SheafOfModules.unit (zeroScheme X L (s.eval (op ⊤))).subscheme.ringCatSheaf)
    (Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k
      ((zeroScheme X L (s.eval (op ⊤))).subschemeι ≫ p)) hP
  rw [← hpush]
  exact hadd

end General

section Surface

variable {k : Type u} [Field k]


/-- **Leaf A4 (dichotomy).** On an abelian surface `B` over `k`, for an invertible `M` with a
regular global section `s` and zero scheme `D = Z(s)` (an effective Cartier divisor),
`2 χ(D, 𝒪_D) = − M·M`. No hypothesis on `ω_B` is taken: it is supplied by leaf A1. -/
theorem chi_zeroScheme (B : Over (Spec (.of k))) [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety k B] (h2 : abelianVarietyDimension B = 2)
    (hdim : topologicalKrullDim B.left ≤ (2 : ℕ))
    (M : B.left.Modules) [SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 M]
    (s : M.sections) (hs : IsRegularSection B.left.sheaf.obj B.left.ringCatSheaf.property s) :
    2 * @eulerCharacteristic k _ (zeroScheme B.left M (s.eval (op ⊤))).subscheme
        ((zeroScheme B.left M (s.eval (op ⊤))).subschemeι ≫ B.hom) _
        (SheafOfModules.unit (zeroScheme B.left M (s.eval (op ⊤))).subscheme.ringCatSheaf)
        (Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k
          ((zeroScheme B.left M (s.eval (op ⊤))).subschemeι ≫ B.hom)) =
      - intersectionNumber k B.hom (𝟙 _) 2 hdim ![M, M] := by
  have hA4 := chi_unit_eq_add_chi_zeroScheme k B.hom M s hs (Stacks.Duality.dualModule M)
    (TDichR5.dualTensorIso M)
  have hA2 := TDichR5.chi_dual_eq_of_isInvertible B h2 M
  have hA3 := TDichR5.two_mul_chi_sub B h2 (TDichR5.omega_trivial B h2).2.2 hdim M
  linarith

end Surface

end RamanujanWeil.Arith.TDichR6
