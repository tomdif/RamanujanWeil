import RamanujanWeil.Arith.TDichR2_P1
import RamanujanWeil.Arith.TDichR4_A2Serre
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Additivity
import StacksFrontier.AlgebraicGeometry.InvertibleDual.Evaluation

/-!
# Leaf A3 (dichotomy) — `χ` is quadratic: `2(χ(M) − χ(𝒪)) = M·M`, hence `M·M` is even

Let `X` be proper over a field `k` with `dim X ≤ 2`, `M` invertible and `D` an invertible module
with `D ⊗ M ≅ 𝒪_X` (e.g. `D = M^∨`, the evaluation pairing). By [Stacks, Tag 0BEP]
(`TDichR2.intersectionNumber_two_eq_eulerCharacteristic`) and additivity in the first slot
([Stacks, Tag 0BER], `intersectionNumber_tensor`) applied to `𝒪 ≅ D ⊗ M`:

`0 = 𝒪·M = D·M + M·M`, `D·M = χ(𝒪) − χ(D) − χ(M) + χ(𝒪)`,

so `M·M = χ(D) + χ(M) − 2χ(𝒪)` (`selfIntersection_eq_of_tensor_iso_unit`). On an abelian surface
with `ω_B ≅ 𝒪_B` (output of leaf A1), leaf A2 gives `χ(M^∨) = χ(M)`, whence
`2(χ(M) − χ(𝒪)) = M·M` (`two_mul_chi_sub`) and `M·M` is even (`even_selfIntersection`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.Groupoids

universe u

noncomputable section

namespace RamanujanWeil.Arith.TDichR5

section General

variable (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p]

/-- Both entries of `![A, B]` are invertible when `A` and `B` are. -/
instance isInvertible_vecCons_two (A B : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 B] (j : Fin 2) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (![A, B] j) := by
  fin_cases j
  · exact ‹SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A›
  · exact ‹SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 B›

/-- The dual of an invertible module is invertible ([Stacks, Tags 01CT, 040A]). -/
instance isInvertible_dualModule (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (Stacks.Duality.dualModule M) :=
  Stacks.SheafOfModules.Invertible.isInvertible_dualSheaf X.presheaf X.ringCatSheaf.2 M

/-- The evaluation pairing `M^∨ ⊗ M ≅ 𝒪_X` of an invertible module. -/
def dualTensorIso (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] :
    Scheme.Modules.tensorObj (Stacks.Duality.dualModule M) M ≅
      SheafOfModules.unit X.ringCatSheaf :=
  Stacks.SheafOfModules.Scheme.evaluationIso X M

/-- Generic form, over an invertible `U ≅ 𝒪_X` held as a variable (so that instance search only
ever sees the variable `U`): if `D ⊗ M ≅ U`, then `M·M = χ(D) + χ(M) − 2χ(𝒪_X)`. -/
theorem selfIntersection_eq_aux (hX : topologicalKrullDim X ≤ (2 : ℕ))
    (U M D : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 U]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 D]
    (eU : U ≅ SheafOfModules.unit X.ringCatSheaf)
    (e : Scheme.Modules.tensorObj D M ≅ U) :
    intersectionNumber k p (𝟙 X) 2 hX ![M, M] =
      @eulerCharacteristic k _ X p _ D (SheafOfModules.isCoherent_of_isInvertible k p _) +
        @eulerCharacteristic k _ X p _ M (SheafOfModules.isCoherent_of_isInvertible k p _) -
        2 * @eulerCharacteristic k _ X p _ (SheafOfModules.unit X.ringCatSheaf)
          (Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k p) := by
  have := SheafOfModules.isCoherent_of_isInvertible k p M
  have := SheafOfModules.isCoherent_of_isInvertible k p D
  have := SheafOfModules.isCoherent_of_isInvertible k p U
  have := SheafOfModules.isCoherent_of_isInvertible k p (Scheme.Modules.tensorObj U M)
  have := SheafOfModules.isCoherent_of_isInvertible k p (Scheme.Modules.tensorObj D M)
  have : (SheafOfModules.unit X.ringCatSheaf : X.Modules).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k p
  -- additivity in slot `0` along `U ≅ D ⊗ M`
  have hadd : intersectionNumber k p (𝟙 X) 2 hX ![U, M] =
      intersectionNumber k p (𝟙 X) 2 hX ![D, M] + intersectionNumber k p (𝟙 X) 2 hX ![M, M] :=
    intersectionNumber_tensor k p (𝟙 X) 2 hX 0 ![U, M] ![D, M] ![M, M]
      (fun q hq => by fin_cases q <;> simp_all) (fun q hq => by fin_cases q <;> simp_all) e.symm
  -- Tag 0BEP for `(U, M)` and `(D, M)`
  have hUM : intersectionNumber k p (𝟙 X) 2 hX ![U, M] =
      eulerCharacteristic k p (Scheme.Modules.tensorObj U M) - eulerCharacteristic k p U -
        eulerCharacteristic k p M +
        eulerCharacteristic k p (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
    TDichR2.intersectionNumber_two_eq_eulerCharacteristic k p hX ![U, M]
  have hDM : intersectionNumber k p (𝟙 X) 2 hX ![D, M] =
      eulerCharacteristic k p (Scheme.Modules.tensorObj D M) - eulerCharacteristic k p D -
        eulerCharacteristic k p M +
        eulerCharacteristic k p (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
    TDichR2.intersectionNumber_two_eq_eulerCharacteristic k p hX ![D, M]
  let eUM : Scheme.Modules.tensorObj U M ≅ M :=
    ((Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).mapIso eU).app M ≪≫ TDichR4.tensorUnitIso M
  have h1 : eulerCharacteristic k p (Scheme.Modules.tensorObj U M) = eulerCharacteristic k p M :=
    eulerCharacteristic_eq_of_iso k p eUM
  have h2 : eulerCharacteristic k p (Scheme.Modules.tensorObj D M) = eulerCharacteristic k p U :=
    eulerCharacteristic_eq_of_iso k p e
  have h3 : eulerCharacteristic k p U =
      eulerCharacteristic k p (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
    eulerCharacteristic_eq_of_iso k p eU
  have key : intersectionNumber k p (𝟙 X) 2 hX ![M, M] =
      eulerCharacteristic k p D + eulerCharacteristic k p M -
        2 * eulerCharacteristic k p (SheafOfModules.unit X.ringCatSheaf : X.Modules) := by
    rw [h1, h3] at hUM
    rw [h2, h3] at hDM
    linarith
  exact key

/-- **Self-intersection through Euler characteristics.** On a scheme of dimension `≤ 2` proper
over `k`, if `D ⊗ M ≅ 𝒪_X` with `M, D` invertible, then `M·M = χ(D) + χ(M) − 2χ(𝒪_X)`. -/
theorem selfIntersection_eq_of_tensor_iso_unit (hX : topologicalKrullDim X ≤ (2 : ℕ))
    (M D : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 D]
    (e : Scheme.Modules.tensorObj D M ≅ SheafOfModules.unit X.ringCatSheaf) :
    intersectionNumber k p (𝟙 X) 2 hX ![M, M] =
      @eulerCharacteristic k _ X p _ D (SheafOfModules.isCoherent_of_isInvertible k p _) +
        @eulerCharacteristic k _ X p _ M (SheafOfModules.isCoherent_of_isInvertible k p _) -
        2 * @eulerCharacteristic k _ X p _ (SheafOfModules.unit X.ringCatSheaf)
          (Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k p) :=
  @selfIntersection_eq_aux k _ X p _ hX (SheafOfModules.unit X.ringCatSheaf) M D
    (Stacks.SheafOfModules.isInvertible_unit _ _) _ _ (Iso.refl _) e

end General

section Surface

variable {k : Type u} [Field k]

/-- **Leaf A3 (dichotomy).** On an abelian surface `B` over `k` with `ω_B ≅ 𝒪_B` (output of leaf
A1), for every invertible `M`: `2 (χ(M) − χ(𝒪_B)) = M·M`. -/
theorem two_mul_chi_sub (B : Over (Spec (.of k))) [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety k B] (h2 : abelianVarietyDimension B = 2)
    (hω : Nonempty (Stacks.Duality.dualizingModule B.hom ≅
      SheafOfModules.unit B.left.ringCatSheaf))
    (hdim : topologicalKrullDim B.left ≤ (2 : ℕ))
    (M : B.left.Modules) [SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 M] :
    2 * (@eulerCharacteristic k _ B.left B.hom _ M
          (SheafOfModules.isCoherent_of_isInvertible k B.hom _) -
        @eulerCharacteristic k _ B.left B.hom _ (SheafOfModules.unit B.left.ringCatSheaf)
          (Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k B.hom)) =
      intersectionNumber k B.hom (𝟙 _) 2 hdim ![M, M] := by
  rw [selfIntersection_eq_of_tensor_iso_unit k B.hom hdim M (Stacks.Duality.dualModule M)
    (dualTensorIso M)]
  have hA2 := TDichR4.chi_dual_eq_of_isInvertible B h2 hω M
  linarith

/-- **Leaf A3 (dichotomy), corollary.** The self-intersection of an invertible module on an
abelian surface with `ω_B ≅ 𝒪_B` is even. -/
theorem even_selfIntersection (B : Over (Spec (.of k))) [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety k B] (h2 : abelianVarietyDimension B = 2)
    (hω : Nonempty (Stacks.Duality.dualizingModule B.hom ≅
      SheafOfModules.unit B.left.ringCatSheaf))
    (hdim : topologicalKrullDim B.left ≤ (2 : ℕ))
    (M : B.left.Modules) [SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 M] :
    Even (intersectionNumber k B.hom (𝟙 _) 2 hdim ![M, M]) := by
  rw [← two_mul_chi_sub B h2 hω hdim M]
  exact even_two_mul _

/-- The dimension hypothesis of `two_mul_chi_sub` holds on every abelian surface. -/
theorem topologicalKrullDim_le_two (B : Over (Spec (.of k))) [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety k B] (h2 : abelianVarietyDimension B = 2) :
    topologicalKrullDim B.left ≤ (2 : ℕ) :=
  (TDichR4.abelianSurface_dim B h2).1.le

end Surface

end RamanujanWeil.Arith.TDichR5

