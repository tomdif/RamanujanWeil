import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PolynomialAlgebra

/-!
# Base change of the affine coordinate ring of a Weierstrass curve

For a field extension `L / K` and a Weierstrass curve `W` over `K`,
`L ⊗_K K[W] ≃ₐ[L] L[W_L]`, where `W_L = W.baseChange L`.

This is the ring-theoretic input for identifying the chart `D₊(z)` of `E_W = projOf W ×_K k̄`
with `Spec k̄[W_k̄]` (item 2 of `ChartDivisorClass`, `docs/ARITH_DEURING_G7_CHARTDEDEKIND.md`):
the base change of Stacks' `chartZ W : Spec K[W] ⟶ projOf W` has source
`Spec (K[W] ⊗_K k̄) ≅ Spec k̄[W_k̄]`.
-/

open Polynomial TensorProduct
open scoped Polynomial.Bivariate

namespace RamanujanWeil.ChartBaseChange

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (W : WeierstrassCurve.Affine K)

/-- `L ⊗_K K[X] ≃ₐ[L] L[X]`. -/
noncomputable abbrev polyTensor : L ⊗[K] K[X] ≃ₐ[L] L[X] := (polyEquivTensor' K L).symm

/-- On `K[X]`, `x ↦ polyTensor (1 ⊗ x)` is coefficientwise `algebraMap K L`. -/
lemma polyTensor_includeRight (p : K[X]) :
    polyTensor (K := K) (L := L) (Algebra.TensorProduct.includeRight p) =
      p.map (algebraMap K L) := by
  change (polyEquivTensor K L).symm ((1 : L) ⊗ₜ p) = _
  rw [polyEquivTensor_symm_apply_tmul_eq_smul, one_smul]

/-- The composite `K[X] → L ⊗_K K[X] → L[X]` is `mapRingHom (algebraMap K L)`. -/
lemma polyTensor_comp_includeRight :
    (polyTensor (K := K) (L := L)).toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := K[X])).toRingHom =
      mapRingHom (algebraMap K L) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · change polyTensor (K := K) (L := L) (Algebra.TensorProduct.includeRight (C a)) =
      (C a).map (algebraMap K L)
    exact polyTensor_includeRight (C a)
  · change polyTensor (K := K) (L := L) (Algebra.TensorProduct.includeRight X) =
      (X : K[X]).map (algebraMap K L)
    exact polyTensor_includeRight X

/-- The image of `W(X, Y)` under `1 ⊗ -` is a polynomial over `L ⊗_K K[X]`. -/
noncomputable abbrev polyTensorRight : (L ⊗[K] K[X])[X] :=
  W.polynomial.map (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := K[X])).toRingHom

lemma map_polyTensorRight :
    (polyTensorRight (L := L) W).map (polyTensor (K := K) (L := L) : L ⊗[K] K[X] →+* L[X]) =
      (W.baseChange L).polynomial := by
  rw [polyTensorRight, Polynomial.map_map]
  change W.polynomial.map ((polyTensor (K := K) (L := L)).toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := K[X])).toRingHom) = _
  rw [polyTensor_comp_includeRight]
  exact (WeierstrassCurve.Affine.map_polynomial (W := W) (algebraMap K L)).symm

/-- **Base change of the coordinate ring**: `L ⊗_K K[W] ≃ₐ[L] L[W_L]`. -/
noncomputable def coordinateRingTensorEquiv :
    L ⊗[K] W.CoordinateRing ≃ₐ[L] (W.baseChange L).CoordinateRing :=
  (AdjoinRoot.tensorAlgEquiv (R := K) (S := K[X]) (T := L) W.polynomial
      (polyTensorRight (L := L) W) rfl).trans
    (AdjoinRoot.mapAlgEquiv (polyTensor (K := K) (L := L)) (polyTensorRight (L := L) W)
      (W.baseChange L).polynomial (Associated.of_eq (map_polyTensorRight W)))

end RamanujanWeil.ChartBaseChange
