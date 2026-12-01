import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorIntersectionProper
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeIdealSheaf
import StacksFrontier.AlgebraicGeometry.Variety.Curve.DegreeAdditivity
import StacksFrontier.AlgebraicGeometry.RegularSectionSequence.Basic

/-!
# Leaf A5 — the zero scheme `Θ = Z(t)` of a nonzero section on an integral proper surface

Let `X` be an integral scheme, proper over a field `k`, of dimension `≤ 2`, `L` an invertible
`𝒪_X`-module and `t ∈ Γ(X, L)` nonzero, `Θ := Z(t)`. Then

* `Θ` is an effective Cartier divisor (`isEffectiveCartierDivisor_theta`);
* `dim Θ ≤ 1` (`topologicalKrullDim_theta_le`), and `dim Θ = 1` when `dim X = 2` and `Θ ≠ ∅`;
* `(L · L) = (L · Θ)` ([Stacks, Tag 0BEU], `selfIntersection_eq_theta`);
* `Θ ≠ ∅` as soon as `(L · L) ≠ 0` (`nonempty_theta_of_selfIntersection_ne_zero`).
-/

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

namespace RamanujanWeil.Arith.TDich3

open Stacks.RegularSectionSequence

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  [IsIntegral X] (L : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

omit [IsIntegral X] in
/-- The invertibility instance in the spelling `X.sheaf.obj` used by the divisor library. -/
theorem isInvertible_sheafObj :
    SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := ‹_›

/-- On an integral scheme a nonzero section of an invertible module is a nonzerodivisor on
sections over every open. -/
theorem theta_hreg (t : Γ(L, ⊤)) (ht : t ≠ 0) :
    ∀ U : X.Opens, Function.Injective fun r : Γ(X, U) =>
      r • L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t :=
  haveI := isInvertible_sheafObj L
  fun U _ _ h => eq_of_smul_map_le_top_eq_of_isIntegral L t ht U h

/-- **`Θ = Z(t)` is an effective Cartier divisor.** -/
theorem isEffectiveCartierDivisor_theta (t : Γ(L, ⊤)) (ht : t ≠ 0) :
    Stacks.Divisors.IsEffectiveCartierDivisor (zeroScheme X L t) :=
  haveI := isInvertible_sheafObj L
  isEffectiveCartierDivisor_zeroScheme_of_ne_zero L t ht

include f in
/-- **`dim Θ ≤ 1`.** -/
theorem topologicalKrullDim_theta_le
    (hd : topologicalKrullDim X ≤ ((1 + 1 : ℕ) : WithBot ℕ∞)) (t : Γ(L, ⊤)) (ht : t ≠ 0) :
    topologicalKrullDim (zeroScheme X L t).subscheme ≤ ((1 : ℕ) : WithBot ℕ∞) :=
  haveI := isEffectiveCartierDivisor_theta L t ht
  topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k f (𝟙 X) 1 hd
    (zeroScheme X L t)

include f in
/-- **`dim Θ = 1`** when `dim X = 2` and `Θ` is nonempty. -/
theorem topologicalKrullDim_theta_eq
    (hd : topologicalKrullDim X = ((1 + 1 : ℕ) : WithBot ℕ∞)) (t : Γ(L, ⊤)) (ht : t ≠ 0)
    [Nonempty (zeroScheme X L t).subscheme] :
    topologicalKrullDim (zeroScheme X L t).subscheme = ((1 : ℕ) : WithBot ℕ∞) :=
  topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k f (zeroScheme X L t)
    (isEffectiveCartierDivisor_theta L t ht) hd

/-- `L ≅ 𝒪_X(Θ)`, read after pulling back along the identity. -/
def pullbackIdIsoTheta (t : Γ(L, ⊤)) (ht : t ≠ 0) :
    (Scheme.Modules.pullback (𝟙 X)).obj L ≅
      (Stacks.Divisors.invertibleSheaf (zeroScheme X L t) : X.Modules) :=
  haveI := isInvertible_sheafObj L
  (Scheme.Modules.pullbackId X).app L ≪≫ invertibleSheafIsoZeroScheme L t (theta_hreg L t ht)

/-- **[Stacks, Tag 0BEU] for `Θ`: `(L · L) = (L · Θ)`.** -/
theorem selfIntersection_eq_theta
    (hd : topologicalKrullDim X ≤ ((1 + 1 : ℕ) : WithBot ℕ∞)) (t : Γ(L, ⊤)) (ht : t ≠ 0) :
    intersectionNumber k f (𝟙 X) (1 + 1) hd (fun _ => L) =
      intersectionNumber k f (zeroScheme X L t).subschemeι 1
        (topologicalKrullDim_theta_le k f L hd t ht) (fun _ => L) := by
  have := isEffectiveCartierDivisor_theta L t ht
  rw [intersectionNumber_eq_of_isEffectiveCartierDivisor' k f (𝟙 X) 1 hd (fun _ => L)
    (zeroScheme X L t) (pullbackIdIsoTheta L t ht)]
  simp only [Category.comp_id]

omit [IsIntegral X] in
/-- An intersection number along a closed subscheme with no points vanishes. -/
theorem intersectionNumber_eq_zero_of_isEmpty {Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] [IsEmpty Z] (d : ℕ) (hd : topologicalKrullDim Z ≤ d)
    (M : Fin d → X.Modules) [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M j)] :
    intersectionNumber k f i d hd M = 0 := by
  rw [intersectionNumber_eq_sum_eulerCharacteristic]
  refine Finset.sum_eq_zero fun T _ => ?_
  rw [eulerCharacteristic_eq_zero_of_isEmpty, mul_zero]

/-- **`Θ ≠ ∅` when `(L · L) ≠ 0`.** -/
theorem nonempty_theta_of_selfIntersection_ne_zero
    (hd : topologicalKrullDim X ≤ ((1 + 1 : ℕ) : WithBot ℕ∞)) (t : Γ(L, ⊤)) (ht : t ≠ 0)
    (hLL : intersectionNumber k f (𝟙 X) (1 + 1) hd (fun _ => L) ≠ 0) :
    Nonempty (zeroScheme X L t).subscheme := by
  by_contra hcon
  have : IsEmpty (zeroScheme X L t).subscheme := not_nonempty_iff.mp hcon
  exact hLL ((selfIntersection_eq_theta k f L hd t ht).trans
    (intersectionNumber_eq_zero_of_isEmpty k f _ 1 _ _))

/-- **Leaf A5.** -/
theorem theta_basic (hd : topologicalKrullDim X ≤ ((1 + 1 : ℕ) : WithBot ℕ∞))
    (t : Γ(L, ⊤)) (ht : t ≠ 0) :
    Stacks.Divisors.IsEffectiveCartierDivisor (zeroScheme X L t) ∧
      ∃ hΘ : topologicalKrullDim (zeroScheme X L t).subscheme ≤ ((1 : ℕ) : WithBot ℕ∞),
        intersectionNumber k f (𝟙 X) (1 + 1) hd (fun _ => L) =
          intersectionNumber k f (zeroScheme X L t).subschemeι 1 hΘ (fun _ => L) ∧
        (intersectionNumber k f (𝟙 X) (1 + 1) hd (fun _ => L) ≠ 0 →
          Nonempty (zeroScheme X L t).subscheme) :=
  ⟨isEffectiveCartierDivisor_theta L t ht, topologicalKrullDim_theta_le k f L hd t ht,
    selfIntersection_eq_theta k f L hd t ht,
    nonempty_theta_of_selfIntersection_ne_zero k f L hd t ht⟩

end RamanujanWeil.Arith.TDich3

