import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVarietyEquivalentDefinitions
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.ZPowFiniteLocallyFree
import StacksFrontier.AlgebraicGeometry.GroupScheme.Differentials
import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizingModule
import StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.DerivedStructureSheaf
import StacksFrontier.AlgebraicGeometry.Duality.CompactGeneration.QcqsCompactGeneration
import StacksFrontier.AlgebraicGeometry.QuasiCoherent.Coherator.QcqsPushforwardAnyModel
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Equidimensional
import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeSmoothness
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.DifferentialsRank
import StacksFrontier.AlgebraicGeometry.Different.TheDifferent.SmoothFlat
import StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree
import StacksFrontier.AlgebraicGeometry.Modules.FiniteLocallyFree
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreePowerSheafify
import StacksFrontier.Topology.Sheaves.Cohomology.Torsors.GeneratorsOfARankOneModule
import StacksFrontier.AlgebraicGeometry.DeRham.Complex.DifferentialForms

/-!
# Leaf A1 — an abelian surface has trivial canonical bundle

Let `B` be an abelian variety of dimension `2` over a field `k`. Then

* `B ⟶ Spec k` is smooth of relative dimension `2`
  (`smoothOfRelativeDimension_of_isAbelianVariety`);
* `Ω_{B/k}` is free of rank `2` ([Stacks, Tag 047I] plus the rank of `Ω` at a point,
  `nonempty_equiv_fin_of_iso_free`), so `⋀² Ω_{B/k} ≅ 𝒪_B`
  (`nonempty_exteriorPower_iso_unit`);
* `ω_{B/k} ≅ ⋀² Ω_{B/k} ≅ 𝒪_B` ([Stacks, Tag 0FVV (7)]), `omega_trivial`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.MonObj
open TopologicalSpace

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

noncomputable section

namespace RamanujanWeil.Arith.TDich5

open Stacks.Groupoids

variable {k : Type u} [Field k]

/-! The two results of `StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.
SmoothEquidimensionalOverField`, restated here because that module has no build product. -/

/-- A scheme over a field, equidimensional of dimension `d`, is of relative dimension `d`. -/
theorem relativeDimension_of_equidimensional' {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (hequi : TopologicalSpace.Equidimensional X)
    (d : ℕ) (hdim : topologicalKrullDim X = d) : RelativeDimension f d := by
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  intro s _
  have hpre : f.base ⁻¹' {s} = (Set.univ : Set X) := by
    ext y
    simp [Subsingleton.elim (f.base y) s]
  let e : f.fiber s ≃ₜ X :=
    (f.fiberHomeo s).trans ((Homeomorph.setCongr hpre).trans (Homeomorph.Set.univ X))
  exact ⟨TopologicalSpace.Equidimensional.of_homeomorph e hequi,
    (IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph).trans hdim⟩

/-- A smooth scheme over a field, equidimensional of dimension `d`, is smooth of relative
dimension `d`. -/
theorem smoothOfRelativeDimension_of_equidimensional' {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] (hequi : TopologicalSpace.Equidimensional X) (d : ℕ)
    (hdim : topologicalKrullDim X = d) : SmoothOfRelativeDimension d f :=
  Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq f d fun x =>
    topologicalKrullDimAt_fiber_eq_of_relativeDimension f ⊤ d
      (RelativeDimension.comp_isOpenImmersion (⊤ : X.Opens).ι f
        (relativeDimension_of_equidimensional' f hequi d hdim)) x trivial

/-- An abelian variety of dimension `d` is smooth of relative dimension `d`. -/
theorem smoothOfRelativeDimension_of_isAbelianVariety (B : Over (Spec (.of k))) [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety k B] {d : ℕ} (hd : abelianVarietyDimension B = d) :
    SmoothOfRelativeDimension d B.hom := by
  have : Smooth B.hom := smooth_of_isAbelianVariety k B
  have : IrreducibleSpace B.left :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton B.hom
  refine smoothOfRelativeDimension_of_equidimensional' B.hom
    (TopologicalSpace.Equidimensional.of_preirreducibleSpace _) d ?_
  rw [topologicalKrullDim_eq_abelianVarietyDimension B, hd]

/-- A sheaf of modules isomorphic to a free sheaf on `I` has locally free generators data all of
whose index types are `I`. -/
theorem exists_isLocallyFreeData_of_iso_free {X : Scheme.{u}}
    {M : SheafOfModules.{u} X.ringCatSheaf} {I : Type u}
    (e : M ≅ SheafOfModules.free (R := X.ringCatSheaf) I) :
    ∃ q : M.LocalGeneratorsData.{u}, q.IsLocallyFreeData ∧
      ∀ i, Nonempty ((q.generators i).I ≃ I) :=
  ⟨Stacks.FiniteLocallyFree.localGeneratorsDataOfIsIso e.inv
    (SheafOfModules.free.generatingSections (R := X.ringCatSheaf) I).localGeneratorsData,
   inferInstance, fun _ => ⟨Equiv.refl _⟩⟩

/-- **The index set of a free presentation of `Ω` has the relative dimension as cardinality.**
If `f` is smooth of relative dimension `n ≠ 0`, `X` is nonempty and `Ω_{X/S} ≅ 𝒪_X^{(I)}`, then
`I ≃ Fin n`: compare the stalk of `Ω` at a point (free on `I`) with its rank (Tag 02G1). -/
theorem nonempty_equiv_fin_of_iso_free {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ) (hn : n ≠ 0)
    [SmoothOfRelativeDimension n f] (x : X) {I : Type u}
    (e : Scheme.Hom.relativeDifferentials f ≅ SheafOfModules.free (R := X.ringCatSheaf) I) :
    Nonempty (I ≃ Fin n) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth n f
  obtain ⟨q, hq, hqI⟩ :=
    exists_isLocallyFreeData_of_iso_free (M := Scheme.Hom.relativeDifferentials f) e
  obtain ⟨i, hi⟩ := ((Opens.coversTop_iff (X : Type u) q.X).mp q.coversTop).exists_mem x
  obtain ⟨φ⟩ := Stacks.StalkFreeBridge.nonempty_stalkLinearEquiv_of_isLocallyFreeData
    (Scheme.Hom.relativeDifferentials f) q (hq := hq) i hi
  obtain ⟨τ⟩ := hqI i
  have h1 := finrank_stalk_relativeDifferentials_eq_fiberDimensionAt f x
  rw [topologicalKrullDimAt_fiber_eq_of_smoothOfRelativeDimension f n (f x) (f.asFiber x)] at h1
  have h2 := h1
  norm_cast at h2
  have h3 : Module.finrank (ToType (X.presheaf.stalk x))
      ((q.generators i).I →₀ ToType (X.presheaf.stalk x)) = n :=
    φ.finrank_eq.symm.trans h2
  have hpos : 0 < Module.finrank (ToType (X.presheaf.stalk x))
      ((q.generators i).I →₀ ToType (X.presheaf.stalk x)) := by omega
  have : Module.Finite (ToType (X.presheaf.stalk x))
      ((q.generators i).I →₀ ToType (X.presheaf.stalk x)) :=
    Module.finite_of_finrank_pos hpos
  have : Finite (q.generators i).I := Module.Finite.finite_basis
    (Finsupp.basisSingleOne : Module.Basis (q.generators i).I (ToType (X.presheaf.stalk x))
      ((q.generators i).I →₀ ToType (X.presheaf.stalk x)))
  have := Fintype.ofFinite (q.generators i).I
  rw [Module.finrank_finsupp_self] at h3
  exact ⟨τ.symm.trans (Fintype.equivFinOfCardEq h3)⟩

/-- **`⋀²` of a free module of rank `2` is the structure sheaf.** -/
theorem nonempty_exteriorPower_two_iso_unit_of_iso_free {X : Scheme.{u}} (F : X.Modules)
    {I : Type u} (hI : Nonempty (I ≃ Fin 2))
    (e : F ≅ SheafOfModules.free (R := X.ringCatSheaf) I) :
    Nonempty (Scheme.Modules.exteriorPower F 2 ≅ SheafOfModules.unit X.ringCatSheaf) := by
  obtain ⟨σ⟩ := hI
  letI : LinearOrder I := LinearOrder.lift' σ σ.injective
  have : Finite I := Finite.of_equiv _ σ.symm
  let := Fintype.ofFinite I
  have hcard : Fintype.card I = 2 := by simpa using Fintype.card_congr σ
  let u : Set.powersetCard I 2 := ⟨Finset.univ, Finset.card_univ.trans hcard⟩
  letI : Unique (Set.powersetCard I 2) := ⟨⟨u⟩, fun s => Subtype.ext
    (Finset.eq_univ_of_card _ ((Set.powersetCard.card_eq s).trans hcard.symm))⟩
  let e' : F ≅ SheafOfModules.free
      (R := Sheaf.toRingCat (Opens.grothendieckTopology X) X.sheaf) I := e
  let i₁ := Stacks.SheafOfModules.exteriorPowerFreeIsoOfIso (Opens.grothendieckTopology X)
    (Osharp := X.sheaf) 2 (_root_.SheafOfModules.algebras _ F) e'
  let i₂ := Stacks.Cohomology.Generators.freeUniqueIsoUnit
    (Sheaf.toRingCat (Opens.grothendieckTopology X) X.sheaf) (I := Set.powersetCard I 2)
  exact ⟨i₁ ≪≫ i₂⟩

/-- **Leaf A1, unconditional part.** An abelian surface `B` over a field `k` is smooth of
relative dimension `2`, and `⋀² Ω_{B/k} ≅ 𝒪_B`. -/
theorem smooth_and_exteriorPower_trivial (B : Over (Spec (.of k))) [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety k B] (h2 : abelianVarietyDimension B = 2) :
    SmoothOfRelativeDimension 2 B.hom ∧
    Nonempty (Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials B.hom) 2 ≅
      SheafOfModules.unit B.left.ringCatSheaf) := by
  have hsm : SmoothOfRelativeDimension 2 B.hom :=
    smoothOfRelativeDimension_of_isAbelianVariety B h2
  have : GrpObj (Over.mk B.hom) := inferInstanceAs (GrpObj B)
  obtain ⟨I, ⟨e⟩⟩ :=
    GroupSchemeDifferentials.exists_free_iso_relativeDifferentials_of_field k B.left B.hom
  have x : B.left := (η[B] : 𝟙_ (Over (Spec (.of k))) ⟶ B).left (IsLocalRing.closedPoint k)
  have hI := nonempty_equiv_fin_of_iso_free B.hom 2 (by norm_num) x e
  exact ⟨hsm, nonempty_exteriorPower_two_iso_unit_of_iso_free _ hI e⟩

/-- **Leaf A1.** For an abelian surface `B` over `k`: `B` is smooth of relative dimension `2`,
`⋀² Ω_{B/k} ≅ 𝒪_B`, and `ω_{B/k} ≅ 𝒪_B`.

The hypothesis `h0FVV` is [Stacks, Tag 0FVV (7)] for `B` (`ω_X ≅ ⋀^d Ω_{X/k}` for `X` smooth
proper of relative dimension `d` over a field): it is the second component of
`Stacks.Duality.nonempty_relativeDualizingComplex_iso_and_relativeDualizingModule_iso_of_smooth`
at `d = 2`, proved in `StacksFrontier/AlgebraicGeometry/Duality/ProperOverField/
SmoothDualizingModule.lean`, whose module (and ~320 transitive dependencies) has no `.olean` in
this checkout, so it cannot be imported here. -/
theorem omega_trivial (B : Over (Spec (.of k))) [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety k B] (h2 : abelianVarietyDimension B = 2) :
    haveI : CompactSpace B.left := QuasiCompact.compactSpace_of_compactSpace B.hom
    haveI : QuasiSeparatedSpace B.left := quasiSeparatedSpace_of_quasiSeparated B.hom
    Nonempty (Stacks.Duality.relativeDualizingModule B.hom
        (Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs B.hom)
        (Stacks.Duality.DerivedPushforward.derivedStructureSheaf (Spec (.of k))) ≅
      Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials B.hom) ((2 : ℕ) : ℤ)) →
    SmoothOfRelativeDimension 2 B.hom ∧
    Nonempty (Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials B.hom) 2 ≅
      SheafOfModules.unit B.left.ringCatSheaf) ∧
    Nonempty (Stacks.Duality.relativeDualizingModule B.hom
        (Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs B.hom)
        (Stacks.Duality.DerivedPushforward.derivedStructureSheaf (Spec (.of k))) ≅
      SheafOfModules.unit B.left.ringCatSheaf) := by
  intro h0FVV
  obtain ⟨hsm, ⟨w⟩⟩ := smooth_and_exteriorPower_trivial B h2
  obtain ⟨ω⟩ := h0FVV
  exact ⟨hsm, ⟨w⟩, ⟨ω ≪≫ w⟩⟩

end RamanujanWeil.Arith.TDich5

