import RamanujanWeil.Arith.TDich5_A1
import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.DimensionFormula
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.OverAField
import StacksFrontier.AlgebraicGeometry.CoherentKernel.Basic
import StacksFrontier.AlgebraicGeometry.SheafRankOne.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.ReflexiveEquivalence.StalkDescent
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalSheafTensor
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHom

/-!
# Leaf A2 (dichotomy) — Serre-duality symmetry `χ(ℰ^∨) = χ(ℰ)`, Serre-independent part

The Serre-duality input ([Stacks, Tag 0FW0], `Stacks.Duality.bijective_serrePairing`) lives in
`StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.SerreDualityLocallyFree`, which (with
~116 transitive dependencies) has no `.olean` yet; the deduction from it is
`RamanujanWeil/Arith/TDichR4_A2Serre.lean`. This file proves everything else:

* `finsum_reflect`, `eulerCharacteristic_eq_of_finrank_reflect`: if
  `dim Hⁿ(𝒢) = dim Hᵈ⁻ⁿ(ℰ)` for `n ≤ d` and both vanish above `d`, then `χ(𝒢) = (-1)ᵈ χ(ℰ)`;
* `isCohenMacaulay_of_isAbelianVariety`, `abelianSurface_dim`: an abelian surface is
  Cohen–Macaulay, equidimensional, of dimension `2` (the hypotheses of Tag 0FW0);
* `isFiniteLocallyFree_of_isInvertible'`, `isCoherent_dual`: an invertible module is finite
  locally free, and the dual of a coherent module is coherent;
* `tensorUnitIso`: `𝒪_X ⊗ 𝒢 ≅ 𝒢` for the sheaf tensor product.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.Groupoids

universe u

noncomputable section

namespace RamanujanWeil.Arith.TDichR4

/-- An alternating sum supported in `[0, d]`, reflected `n ↦ d - n`. -/
theorem finsum_reflect (d : ℕ) (a b : ℕ → ℤ) (ha : ∀ n, d < n → a n = 0)
    (hb : ∀ n, d < n → b n = 0) (hab : ∀ n, n ≤ d → a n = b (d - n)) :
    ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * a n = (-1 : ℤ) ^ d * ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * b n := by
  have hsa : (Function.support fun n : ℕ => (-1 : ℤ) ^ n * a n) ⊆ ↑(Finset.range (d + 1)) := by
    intro n hn
    simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hn ⊢
    by_contra h
    exact hn (by rw [ha n (by omega), mul_zero])
  have hsb : (Function.support fun n : ℕ => (-1 : ℤ) ^ n * b n) ⊆ ↑(Finset.range (d + 1)) := by
    intro n hn
    simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hn ⊢
    by_contra h
    exact hn (by rw [hb n (by omega), mul_zero])
  rw [finsum_eq_sum_of_support_subset _ hsa, finsum_eq_sum_of_support_subset _ hsb,
    Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n < d + 1 := Finset.mem_range.mp hn
  rw [hab (d + 1 - 1 - n) (by omega), show d - (d + 1 - 1 - n) = n by omega]
  have hpow : (-1 : ℤ) ^ d = (-1) ^ (d + 1 - 1 - n) * (-1) ^ n := by
    rw [← pow_add, show d + 1 - 1 - n + n = d by omega]
  rw [hpow]
  have h2 : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination (b n * (-1) ^ (d + 1 - 1 - n)) * h2.symm

/-- **Euler characteristics from reflected cohomology dimensions.** If
`dim Hⁿ(X, 𝒢) = dim Hᵈ⁻ⁿ(X, ℰ)` for `n ≤ d` and both vanish in degrees `> d`, then
`χ(𝒢) = (-1)ᵈ χ(ℰ)`. -/
theorem eulerCharacteristic_eq_of_finrank_reflect {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (G E : X.Modules) [G.IsCoherent] [E.IsCoherent]
    (d : ℕ)
    (hG : ∀ n, d < n → Module.finrank k (cohomologyOverField k f G n) = 0)
    (hE : ∀ n, d < n → Module.finrank k (cohomologyOverField k f E n) = 0)
    (hGE : ∀ n, n ≤ d → Module.finrank k (cohomologyOverField k f G n) =
      Module.finrank k (cohomologyOverField k f E (d - n))) :
    eulerCharacteristic k f G = (-1 : ℤ) ^ d * eulerCharacteristic k f E := by
  rw [eulerCharacteristic_eq_finsum, eulerCharacteristic_eq_finsum]
  refine finsum_reflect d _ _ (fun n hn => ?_) (fun n hn => ?_) (fun n hn => ?_)
  · rw [hG n hn]; rfl
  · rw [hE n hn]; rfl
  · rw [hGE n hn]

variable {k : Type u} [Field k]

/-- An abelian variety is Cohen–Macaulay (it is smooth over a field). -/
theorem isCohenMacaulay_of_isAbelianVariety (B : Over (Spec (.of k))) [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety k B] : AlgebraicGeometry.IsCohenMacaulay B.left := by
  have : Smooth B.hom := smooth_of_isAbelianVariety k B
  exact (isCohenMacaulay_iff_forall_fiber_of_field k B.hom).mp
    (isCohenMacaulay_fiber_of_smooth B.hom)

/-- An abelian surface is equidimensional of dimension `2`. -/
theorem abelianSurface_dim (B : Over (Spec (.of k))) [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety k B] (h2 : abelianVarietyDimension B = 2) :
    topologicalKrullDim B.left = (2 : ℕ) ∧ TopologicalSpace.Equidimensional B.left := by
  have : IrreducibleSpace B.left :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton B.hom
  refine ⟨?_, TopologicalSpace.Equidimensional.of_preirreducibleSpace _⟩
  rw [topologicalKrullDim_eq_abelianVarietyDimension B, h2]

/-- The dual `𝓗om(ℰ, 𝒪_X)` of a coherent module on a locally Noetherian scheme is coherent. -/
theorem isCoherent_dual {X : Scheme.{u}} [IsLocallyNoetherian X] (E : X.Modules)
    [E.IsCoherent] :
    (Stacks.SheafOfModules.dualSheaf X.presheaf X.ringCatSheaf.property E).IsCoherent :=
  Stacks.AlgebraicGeometry.ReflexiveEquivalence.isCoherent_dualSheaf E

/-- An invertible module on a scheme is finite locally free. -/
theorem isFiniteLocallyFree_of_isInvertible' {X : Scheme.{u}} (E : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 E] :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) E :=
  have : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
      (R := X.ringCatSheaf) E 1 :=
    Stacks.SheafRankOne.isFiniteLocallyFreeOfRank_one_of_isInvertible_scheme X E
  AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree E 1

/-- `𝒪_X ⊗ 𝒢 ≅ 𝒢` for the sheaf tensor product. -/
def tensorUnitIso {X : Scheme.{u}} (G : X.Modules) :
    ((Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).obj
      (SheafOfModules.unit X.ringCatSheaf)).obj G ≅ G :=
  letI M := SheafOfModules.monoidalCategorySheafTensor.{u, u, u} X.sheaf
  eqToIso (show ((Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).obj
      (SheafOfModules.unit X.ringCatSheaf)).obj G =
      @MonoidalCategoryStruct.tensorObj _ _ M.toMonoidalCategoryStruct
        (@MonoidalCategoryStruct.tensorUnit _ _ M.toMonoidalCategoryStruct) G by
    rw [SheafOfModules.tensorUnit_sheafTensor.{u, u, u} X.sheaf,
      ← SheafOfModules.curriedTensor_sheafTensor.{u, u, u} X.sheaf]
    rfl) ≪≫ @MonoidalCategoryStruct.leftUnitor _ _ M.toMonoidalCategoryStruct G

end RamanujanWeil.Arith.TDichR4
