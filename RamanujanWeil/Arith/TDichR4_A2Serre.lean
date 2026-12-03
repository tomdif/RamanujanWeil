import RamanujanWeil.Arith.TDichR4_A2
import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.SerreDualityLocallyFree

/-!
# Leaf A2 (dichotomy), Serre part — Serre-duality symmetry `χ(ℰ^∨) = χ(ℰ)` on an abelian surface

Let `X` be a proper Cohen–Macaulay scheme over a field `k`, equidimensional of dimension `d`,
with dualizing module `ω_X`. For a finite locally free `ℰ`, Serre duality ([Stacks, Tag 0FW0],
`Stacks.Duality.bijective_serrePairing`) gives `Hⁱ(X, ω_X ⊗ ℰ^∨) ≅ Hᵈ⁻ⁱ(X, ℰ)^∨` for all
integers `i`, hence (with `Hⁿ = 0` for `n < 0`)

`dim Hⁱ(ω_X ⊗ ℰ^∨) = dim Hᵈ⁻ⁱ(ℰ)` and `χ(ω_X ⊗ ℰ^∨) = (-1)ᵈ χ(ℰ)`
(`eulerCharacteristic_dualizing_tensor_dual`).

For an abelian surface `B` (smooth ⇒ Cohen–Macaulay, irreducible of dimension `2`) with
`ω_B ≅ 𝒪_B` (leaf A1) this gives `χ(ℰ^∨) = χ(ℰ)` (`chi_dual_eq`), in particular for every
invertible `M` (`chi_dual_eq_of_isInvertible`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.Duality Stacks.Groupoids
open Stacks.Cohomology.DerivedGlobalCupProduct

universe u

noncomputable section

namespace RamanujanWeil.Arith.TDichR4

section General

attribute [local instance 100000] HasDerivedCategory.standard

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]

/-- `Hⁿ(X, ℱ)` of the cup-product framework is `cohomologyOverField` (for `n ≥ 0`). -/
def sheafCohomologyEquiv (F : X.Modules) (m : ℕ) :
    sheafCohomology f F (m : ℤ) ≃ₗ[k] cohomologyOverField k f F m :=
  let e₁ := ((cohomologyBridge f m).app (singleModule F)).toLinearEquiv
  let e₂ := ((@DerivedCategory.homologyFunctor (ModuleCat.{u} k) _ _ ModuleCat.hasDerivedCategory
    (m : ℤ)).mapIso ((@derivedGlobalSectionsOver k _ X f (Scheme.Modules.hasDerivedCategory X)
      ModuleCat.hasDerivedCategory).mapIso
      ((Scheme.Modules.derivedModelEquivCompQIso X).app
        ((CochainComplex.singleFunctor X.Modules 0).obj F)))).toLinearEquiv
  let e₃ := (cohomologyOverFieldLinearEquivDerivedCohomologyOverField k f F m).symm
  e₁.trans (e₂.trans e₃)

omit [IsProper f] in
/-- `Hⁿ(X, ℱ) = 0` for `n < 0`. -/
theorem finrank_sheafCohomology_of_neg (F : X.Modules) {n : ℤ} (hn : n < 0) :
    Module.finrank k (sheafCohomology f F n) = 0 := by
  have : Subsingleton (cohomologyModule (singleModule F) n) :=
    ModuleCat.subsingleton_of_isZero (isZero_cohomologyModule_singleModule_of_neg F hn)
  have : Subsingleton (sheafCohomology f F n) := this
  exact Module.finrank_zero_of_subsingleton

/-- **Serre duality on dimensions** ([Stacks, Tag 0FW0]): `dim Hⁱ(ω ⊗ ℰ^∨) = dim Hʲ(ℰ)` for
`i + j = d`, all integers. -/
theorem finrank_serre (hCM : AlgebraicGeometry.IsCohenMacaulay X)
    (hequi : TopologicalSpace.Equidimensional X) (d : ℕ) (hd : topologicalKrullDim X = d)
    (E : X.Modules) (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E)
    (i j : ℤ) (hij : i + j = d) :
    Module.finrank k (sheafCohomology f (tensorModule (dualizingModule f) (Stacks.Duality.dualModule E)) i) =
      Module.finrank k (sheafCohomology f E j) := by
  have hb := bijective_serrePairing f hCM hequi d hd E hE i j hij
  rw [(LinearEquiv.ofBijective _ hb).finrank_eq, Subspace.dual_finrank_eq]

/-- `dim Hⁿ(ω ⊗ ℰ^∨) = dim Hᵈ⁻ⁿ(ℰ)` read on `cohomologyOverField`, for `n ≤ d`. -/
theorem finrank_cohomologyOverField_serre (hCM : AlgebraicGeometry.IsCohenMacaulay X)
    (hequi : TopologicalSpace.Equidimensional X) (d : ℕ) (hd : topologicalKrullDim X = d)
    (E : X.Modules) (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E)
    (n : ℕ) (hn : n ≤ d) :
    Module.finrank k (cohomologyOverField k f (tensorModule (dualizingModule f) (Stacks.Duality.dualModule E)) n) =
      Module.finrank k (cohomologyOverField k f E (d - n)) := by
  rw [← (sheafCohomologyEquiv f _ n).finrank_eq, ← (sheafCohomologyEquiv f E (d - n)).finrank_eq]
  exact finrank_serre f hCM hequi d hd E hE n ((d - n : ℕ) : ℤ) (by push_cast [hn]; ring)

/-- Both cohomologies vanish above the dimension. -/
theorem finrank_cohomologyOverField_serre_of_lt (hCM : AlgebraicGeometry.IsCohenMacaulay X)
    (hequi : TopologicalSpace.Equidimensional X) (d : ℕ) (hd : topologicalKrullDim X = d)
    (E : X.Modules) (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E)
    (n : ℕ) (hn : d < n) :
    Module.finrank k (cohomologyOverField k f (tensorModule (dualizingModule f) (Stacks.Duality.dualModule E)) n)
      = 0 ∧ Module.finrank k (cohomologyOverField k f E n) = 0 := by
  constructor
  · rw [← (sheafCohomologyEquiv f _ n).finrank_eq,
      finrank_serre f hCM hequi d hd E hE n ((d : ℤ) - n) (by ring)]
    exact finrank_sheafCohomology_of_neg f E (by omega)
  · rw [← (sheafCohomologyEquiv f E n).finrank_eq,
      ← finrank_serre f hCM hequi d hd E hE ((d : ℤ) - n) n (by ring)]
    exact finrank_sheafCohomology_of_neg f _ (by omega)

/-- **Serre duality for Euler characteristics.** On a proper Cohen–Macaulay scheme over `k`,
equidimensional of dimension `d`, `χ(ω_X ⊗ ℰ^∨) = (-1)ᵈ χ(ℰ)` for finite locally free `ℰ`. -/
theorem eulerCharacteristic_dualizing_tensor_dual (hCM : AlgebraicGeometry.IsCohenMacaulay X)
    (hequi : TopologicalSpace.Equidimensional X) (d : ℕ) (hd : topologicalKrullDim X = d)
    (E : X.Modules) (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E)
    [E.IsCoherent] [(tensorModule (dualizingModule f) (Stacks.Duality.dualModule E)).IsCoherent] :
    eulerCharacteristic k f (tensorModule (dualizingModule f) (Stacks.Duality.dualModule E)) =
      (-1 : ℤ) ^ d * eulerCharacteristic k f E := by
  refine eulerCharacteristic_eq_of_finrank_reflect f _ E d
    (fun n hn => (finrank_cohomologyOverField_serre_of_lt f hCM hequi d hd E hE n hn).1)
    (fun n hn => (finrank_cohomologyOverField_serre_of_lt f hCM hequi d hd E hE n hn).2)
    (fun n hn => finrank_cohomologyOverField_serre f hCM hequi d hd E hE n hn)

/-- **`χ(ℰ^∨) = (-1)ᵈ χ(ℰ)` when `ω_X ≅ 𝒪_X`.** -/
theorem eulerCharacteristic_dual_of_omega_trivial (hCM : AlgebraicGeometry.IsCohenMacaulay X)
    (hequi : TopologicalSpace.Equidimensional X) (d : ℕ) (hd : topologicalKrullDim X = d)
    (hω : Nonempty (dualizingModule f ≅ SheafOfModules.unit X.ringCatSheaf))
    (E : X.Modules) (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E)
    [E.IsCoherent] [(Stacks.Duality.dualModule E).IsCoherent] :
    eulerCharacteristic k f (Stacks.Duality.dualModule E) = (-1 : ℤ) ^ d * eulerCharacteristic k f E := by
  obtain ⟨eω⟩ := hω
  let e : tensorModule (dualizingModule f) (Stacks.Duality.dualModule E) ≅ Stacks.Duality.dualModule E :=
    ((Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).mapIso eω).app (Stacks.Duality.dualModule E) ≪≫
      tensorUnitIso (Stacks.Duality.dualModule E)
  have : (tensorModule (dualizingModule f) (Stacks.Duality.dualModule E)).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso e
  rw [← eulerCharacteristic_eq_of_iso k f e]
  exact eulerCharacteristic_dualizing_tensor_dual f hCM hequi d hd E hE

end General

section Surface

variable {k : Type u} [Field k]

/-- **Leaf A2 (dichotomy).** On an abelian surface `B` over `k` with `ω_B ≅ 𝒪_B` (leaf A1),
`χ(ℰ^∨) = χ(ℰ)` for every finite locally free `ℰ`. -/
theorem chi_dual_eq (B : Over (Spec (.of k))) [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety k B] (h2 : abelianVarietyDimension B = 2)
    (hω : Nonempty (dualizingModule B.hom ≅ SheafOfModules.unit B.left.ringCatSheaf))
    (E : B.left.Modules) (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E)
    [E.IsCoherent] [(Stacks.Duality.dualModule E).IsCoherent] :
    eulerCharacteristic k B.hom (Stacks.Duality.dualModule E) = eulerCharacteristic k B.hom E := by
  obtain ⟨hd, hequi⟩ := abelianSurface_dim B h2
  rw [eulerCharacteristic_dual_of_omega_trivial B.hom (isCohenMacaulay_of_isAbelianVariety B)
    hequi 2 hd hω E hE]
  norm_num

/-- **Leaf A2 (dichotomy), invertible form.** On an abelian surface `B` with `ω_B ≅ 𝒪_B`,
`χ(M^∨) = χ(M)` for every invertible `M`. -/
theorem chi_dual_eq_of_isInvertible (B : Over (Spec (.of k))) [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety k B] (h2 : abelianVarietyDimension B = 2)
    (hω : Nonempty (dualizingModule B.hom ≅ SheafOfModules.unit B.left.ringCatSheaf))
    (M : B.left.Modules)
    [SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 M] :
    haveI : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
    haveI : M.IsCoherent := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible B.left M
    haveI : (Stacks.Duality.dualModule M).IsCoherent := isCoherent_dual M
    eulerCharacteristic k B.hom (Stacks.Duality.dualModule M) = eulerCharacteristic k B.hom M := by
  have : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
  have : M.IsCoherent := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible B.left M
  have : (Stacks.Duality.dualModule M).IsCoherent := isCoherent_dual M
  exact chi_dual_eq B h2 hω M (isFiniteLocallyFree_of_isInvertible' M)

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory in
/-- **Leaf A2 composed with leaf A1.** `χ(M^∨) = χ(M)` for invertible `M` on an abelian surface,
given only [Stacks, Tag 0FVV (7)] for `B` (`ω_B ≅ ⋀² Ω_B`), the remaining hypothesis of
`TDich5.omega_trivial` (whose source `SmoothDualizingModule` is not yet compiled). -/
theorem chi_dual_eq_of_isInvertible_of_0FVV (B : Over (Spec (.of k))) [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety k B] (h2 : abelianVarietyDimension B = 2)
    (h0FVV : Nonempty (Stacks.Duality.relativeDualizingModule B.hom
        (Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs B.hom)
        (Stacks.Duality.DerivedPushforward.derivedStructureSheaf (Spec (.of k))) ≅
      Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials B.hom) ((2 : ℕ) : ℤ)))
    (M : B.left.Modules)
    [SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 M] :
    haveI : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
    haveI : M.IsCoherent := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible B.left M
    haveI : (Stacks.Duality.dualModule M).IsCoherent := isCoherent_dual M
    eulerCharacteristic k B.hom (Stacks.Duality.dualModule M) = eulerCharacteristic k B.hom M :=
  chi_dual_eq_of_isInvertible B h2 (TDich5.omega_trivial B h2 h0FVV).2.2 M

end Surface

end RamanujanWeil.Arith.TDichR4


