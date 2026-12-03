import RamanujanWeil.Arith.TAlbR7_A11
import RamanujanWeil.Arith.TAlbR7_A13b
import StacksFrontier.Topology.Dimension.SpecializingSurjection
import StacksFrontier.Topology.Dimension.NowhereDense
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.ZPowFiniteLocallyFree
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

/-!
# Leaf A14 (albanese): `Σ_u` is dominant and swap invariant

Let `u : X ⟶ B` be the pointed theta-curve map and `Σ_u = (fst ≫ u) * (snd ≫ u) : X × X ⟶ B`.

* `swap_comp_sumU`: `swap ≫ Σ_u = Σ_u` (commutativity of `B`), hence the function-field form
  `range_sumU_subset_swap_fixed`.
* `phiB_comp_sumU`: `Σ_u ≫ φ_B = (Σ_aj)⁻¹` (from A11).
* `isDominant_sumU`: `Σ_u` is dominant, given `dim B = 2` and leaf A10's conclusion `hD`:
  `φ_B ∘ Σ_u` is surjective (A13a/A13b), `φ_B` is proper, so the closure `Y` of the image of
  `Σ_u` surjects onto `J` by a closed map, giving `dim J ≤ dim Y`. If `Y ≠ B`, then `Y` is a
  nowhere-dense closed subset of the irreducible `B`, so `dim Y < dim B = 2 = dim J`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.TAlbR8

/-! ### A topological dominance criterion -/

/-- Let `g : B → J` be a continuous closed map, `s : P → B` with `g ∘ s` surjective, `B`
irreducible Noetherian of finite dimension at most `dim J`, `J` sober. Then `s` has dense
range. -/
theorem denseRange_of_comp_surjective {P B J : Type*} [TopologicalSpace P] [TopologicalSpace B]
    [TopologicalSpace J] [QuasiSober J] [T0Space J] [IrreducibleSpace B]
    [TopologicalSpace.NoetherianSpace B]
    (s : P → B) (g : B → J) (hg : Continuous g) (hgc : IsClosedMap g)
    (hsurj : Function.Surjective (g ∘ s))
    (hfin : topologicalKrullDim B ≠ ⊤) (hdim : topologicalKrullDim B ≤ topologicalKrullDim J) :
    DenseRange s := by
  by_contra hne
  set Y : Set B := closure (Set.range s) with hYdef
  have hYc : IsClosed Y := isClosed_closure
  have hYne : Y ≠ Set.univ := fun h => hne (by
    rw [DenseRange, dense_iff_closure_eq]; exact h)
  -- `g|_Y` is a continuous closed surjection
  let gY : Y → J := fun y => g y.1
  have hgYc : Continuous gY := hg.comp continuous_subtype_val
  have hgYcl : IsClosedMap gY := hgc.comp hYc.isClosedMap_subtype_val
  have hgYs : Function.Surjective gY := by
    intro j
    obtain ⟨p, hp⟩ := hsurj j
    exact ⟨⟨s p, subset_closure (Set.mem_range_self p)⟩, hp⟩
  have h1 : topologicalKrullDim J ≤ topologicalKrullDim Y :=
    Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap gY hgYc hgYs
      (Or.inl hgYcl.specializingMap)
  -- `Y` is nowhere dense
  have hnd : IsNowhereDense Y := by
    rw [hYc.isNowhereDense_iff]
    by_contra hint
    have hdense : Dense (interior Y) :=
      isOpen_interior.dense (Set.nonempty_iff_ne_empty.mpr hint)
    apply hYne
    refine Set.eq_univ_of_univ_subset ?_
    rw [← hdense.closure_eq]
    exact closure_minimal interior_subset hYc
  have hneB : Nonempty B := IrreducibleSpace.toNonempty
  have h2 := hnd.topologicalKrullDim_lt hYc hneB hfin
  exact absurd (h1.trans_lt h2) (not_lt.mpr hdim)

/-- Scheme form: if `s ≫ g` is surjective, `g` is proper, the middle scheme is irreducible
Noetherian of finite dimension `≤ dim` of the target, then `s` is dominant. -/
theorem isDominant_of_comp_surjective {P Bs Js : Scheme.{u}} [IrreducibleSpace Bs]
    [TopologicalSpace.NoetherianSpace Bs] (s : P ⟶ Bs) (g : Bs ⟶ Js) [IsProper g]
    (hs : Surjective (s ≫ g)) (hfin : topologicalKrullDim Bs ≠ ⊤)
    (hdim : topologicalKrullDim Bs ≤ topologicalKrullDim Js) : IsDominant s := by
  refine ⟨denseRange_of_comp_surjective s g g.continuous g.isClosedMap ?_ hfin hdim⟩
  intro j
  obtain ⟨p, hp⟩ := hs.surj j
  exact ⟨p, by rw [Function.comp_apply, ← Scheme.Hom.comp_apply]; exact hp⟩

/-- In a group object, `ι ≫ ι = 𝟙`. -/
theorem ι_comp_ι {C : Type*} [Category C] [CartesianMonoidalCategory C] (G : C) [GrpObj G] :
    ι[G] ≫ ι[G] = 𝟙 G := by
  calc ι[G] ≫ ι[G] = (𝟙 G ≫ ι[G]) ≫ ι[G] := by rw [Category.id_comp]
    _ = ((𝟙 G)⁻¹)⁻¹ := by rw [← Hom.inv_def, ← Hom.inv_def]
    _ = 𝟙 G := inv_inv _

/-! ### Leaf A14 -/

section Theta

open RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ RamanujanWeil.Arith.TAlbR2
  RamanujanWeil.Arith.TAlbR4 RamanujanWeil.Arith.TAlbR5 RamanujanWeil.Arith.TAlbR6
  RamanujanWeil.Arith.TAlbR7 RamanujanWeil.Arith.TAlbR3A13b
  Stacks.PicardFunctor

set_option linter.unusedSectionVars false

attribute [local instance] isAbelianVariety_jacobian

variable {K : Type u} [Field K] [Fintype K]
  {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B] [IsCommMonObj B]
  [IsAbelianVariety (AlgebraicClosure K) B] (T : ThetaCurveGeom B)
  (S : BigFppfSite.{u}) (hX : S.Contains T.X)
  (hk : S.Contains (Spec (.of (AlgebraicClosure K)))) (f : S.obj hX ⟶ S.obj hk)
  (hf : S.inclusion.map f = T.incl ≫ B.hom)
  [IsCurve (AlgebraicClosure K) (S.inclusion.map f)]
  [GeometricallyIrreducible (S.inclusion.map f)] [Smooth (S.inclusion.map f)]
  [IsProper (S.inclusion.map f)] [IsProjectiveVariety (AlgebraicClosure K) (S.inclusion.map f)]
  [(picardFunctor S hX hk f).IsRepresentable]
  (L₀ : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
  (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)

/-- `Σ_u = (fst ≫ u) * (snd ≫ u) : X × X ⟶ B`. -/
abbrev sumU : curveOver S hX hk f ⊗ curveOver S hX hk f ⟶ B :=
  sumMap (curveToB T S hX hk f hf)

/-- **Swap invariance**: `swap ≫ Σ_u = Σ_u` (`B` is commutative). -/
theorem swap_comp_sumU : swap (curveOver S hX hk f) ≫ sumU T S hX hk f hf = sumU T S hX hk f hf :=
  swap_comp_sumMap _

/-- `φ_B ∘ Σ_u = −Σ_aj`, i.e. `(x, y) ↦ aj(x)⁻¹ · aj(y)⁻¹`, given A10's conclusion. -/
theorem sumU_comp_phiB (hD : DifferenceMapDivisor T S hX hk f hf L₀ hL) :
    sumU T S hX hk f hf ≫
        phiB S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL (curveToB T S hX hk f hf) =
      (fst _ _ ≫ abelJacobi S hX hk f T.σ (hσf T S hX hk f hf))⁻¹ *
        (snd _ _ ≫ abelJacobi S hX hk f T.σ (hσf T S hX hk f hf))⁻¹ := by
  rw [sumU, sumMap, MonObj.mul_comp, Category.assoc, Category.assoc,
    curveToB_comp_phiB T S hX hk f hf L₀ hL hD, GrpObj.comp_inv, GrpObj.comp_inv]

/-- `φ_B ∘ Σ_u` is surjective on underlying schemes (A13b's surjectivity of `Σ_aj`). -/
theorem surjective_sumU_comp_phiB (hD : DifferenceMapDivisor T S hX hk f hf L₀ hL) :
    Surjective (sumU T S hX hk f hf ≫
        phiB S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL (curveToB T S hX hk f hf)).left := by
  have hg : genus (S.inclusion.map f) = 2 := by rw [hf]; exact T.genus_eq
  have e : sumU T S hX hk f hf ≫
        phiB S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL (curveToB T S hX hk f hf) =
      swap (curveOver S hX hk f) ≫ TAlbR7A13b.sumAbel S hX hk f T.σ (hσf T S hX hk f hf) ≫
        ι[(jacobianGrp S hX hk f T.σ (hσf T S hX hk f hf)).X] := by
    rw [sumU_comp_phiB T S hX hk f hf L₀ hL hD, ← Hom.inv_def, GrpObj.comp_inv,
      MonObj.comp_mul, ← Category.assoc, ← Category.assoc, lift_fst, lift_snd, mul_inv_rev]
  have h1 := TAlbR7A13b.surjective_sumAbel S hX hk f T.σ (hσf T S hX hk f hf) hg
  have hsw : IsIso (swap (curveOver S hX hk f)).left :=
    ⟨⟨(swap (curveOver S hX hk f)).left,
      by rw [← Over.comp_left, swap_swap, Over.id_left],
      by rw [← Over.comp_left, swap_swap, Over.id_left]⟩⟩
  have hι : IsIso ι[(jacobianGrp S hX hk f T.σ (hσf T S hX hk f hf)).X].left :=
    ⟨⟨ι[(jacobianGrp S hX hk f T.σ (hσf T S hX hk f hf)).X].left,
      by rw [← Over.comp_left, ι_comp_ι, Over.id_left],
      by rw [← Over.comp_left, ι_comp_ι, Over.id_left]⟩⟩
  rw [e, Over.comp_left, Over.comp_left]
  infer_instance

/-- The Jacobian has topological dimension `2`. -/
theorem topologicalKrullDim_jacobian :
    topologicalKrullDim (jacobianGrp S hX hk f T.σ (hσf T S hX hk f hf)).X.left = 2 := by
  have hg : genus (S.inclusion.map f) = 2 := by rw [hf]; exact T.genus_eq
  set A := (jacobianGrp S hX hk f T.σ (hσf T S hX hk f hf)).X
  have : SmoothOfRelativeDimension (genus (S.inclusion.map f)) A.hom :=
    smoothOfRelativeDimension_picardSchemeDegreeComponent S hX hk f T.σ (hσf T S hX hk f hf) 0
  have : Nonempty A.left := ⟨(η[A]).left (IsLocalRing.closedPoint (AlgebraicClosure K))⟩
  rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field
    (genus (S.inclusion.map f)) A.hom, hg]
  rfl

/-- **Leaf A14 (dominance)**: for an abelian surface `B` (`dim B = 2`), and given leaf A10's
conclusion `hD`, the map `Σ_u : X × X ⟶ B` is dominant. -/
theorem isDominant_sumU (hB : Stacks.Groupoids.abelianVarietyDimension B = 2)
    (hD : DifferenceMapDivisor T S hX hk f hf L₀ hL) :
    IsDominant (sumU T S hX hk f hf).left := by
  have hBdim := Stacks.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension B
  rw [hB] at hBdim
  have : IsIntegral B.left :=
    (inferInstance : IsAbelianVariety (AlgebraicClosure K) B).toIsProperVariety.toIsVariety.toIsIntegral
  have : IsProper ((phiB S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL
      (curveToB T S hX hk f hf)).left ≫ (jacobianGrp S hX hk f T.σ (hσf T S hX hk f hf)).X.hom) := by
    rw [Over.w]; infer_instance
  have : IsProper (phiB S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL
      (curveToB T S hX hk f hf)).left :=
    IsProper.of_comp _ ((jacobianGrp S hX hk f T.σ (hσf T S hX hk f hf)).X.hom)
  have : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
  have : CompactSpace B.left := QuasiCompact.compactSpace_of_compactSpace B.hom
  have : IsNoetherian B.left := {}
  have hs := surjective_sumU_comp_phiB T S hX hk f hf L₀ hL hD
  rw [Over.comp_left] at hs
  exact isDominant_of_comp_surjective _ _ hs
    (by rw [hBdim]; decide)
    (by rw [hBdim, topologicalKrullDim_jacobian T S hX hk f hf]; exact le_rfl)

/-- **Leaf A14 (function-field swap invariance)**: the image of `K(B) → K(X × X)` under `Σ_u`
is fixed by the swap. -/
theorem range_sumU_subset_swap_fixed (hB : Stacks.Groupoids.abelianVarietyDimension B = 2)
    (hD : DifferenceMapDivisor T S hX hk f hf L₀ hL) :
    haveI : IsIntegral B.left :=
      (inferInstance : IsAbelianVariety (AlgebraicClosure K) B).toIsProperVariety.toIsVariety.toIsIntegral
    haveI := isDominant_sumU T S hX hk f hf L₀ hL hB hD
    Set.range (dominantFunctionFieldMap (sumU T S hX hk f hf).left) ⊆
      {x | dominantFunctionFieldMap (swap (curveOver S hX hk f)).left x = x} := by
  have : IsIntegral B.left :=
    (inferInstance : IsAbelianVariety (AlgebraicClosure K) B).toIsProperVariety.toIsVariety.toIsIntegral
  have := isDominant_sumU T S hX hk f hf L₀ hL hB hD
  have hsw : IsIso (swap (curveOver S hX hk f)).left :=
    ⟨⟨(swap (curveOver S hX hk f)).left,
      by rw [← Over.comp_left, swap_swap, Over.id_left],
      by rw [← Over.comp_left, swap_swap, Over.id_left]⟩⟩
  have : IsDominant (swap (curveOver S hX hk f)).left :=
    ⟨(Scheme.Hom.surjective _).denseRange⟩
  rintro _ ⟨y, rfl⟩
  have e : (swap (curveOver S hX hk f)).left ≫ (sumU T S hX hk f hf).left =
      (sumU T S hX hk f hf).left := by
    rw [← Over.comp_left, swap_comp_sumU]
  have h := (Stacks.Chow.dominantFunctionFieldMap_comp _ _).symm.trans
    (dominantFunctionFieldMap_congr e)
  exact RingHom.congr_fun h y

end Theta


end RamanujanWeil.Arith.TAlbR8
