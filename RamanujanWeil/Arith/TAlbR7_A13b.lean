import RamanujanWeil.Arith.TAlbR3_A13b
import StacksFrontier.AlgebraicGeometry.Picard.HilbertPointAddition
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.GenericRank
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.LocalAtTarget
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Finrank
import StacksFrontier.AlgebraicGeometry.Picard.AbelMapSurjective
import StacksFrontier.AlgebraicGeometry.Picard.AbelMapBirational
import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.NormalizedRepresentable
import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.Representability
import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.PicardCurveRepresentable
import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.DegreeComponentProper
import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.JacobianPointGroup
import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.Jacobian
import StacksFrontier.AlgebraicGeometry.PicardScheme.Jacobian.CurveBridges
import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeCurve
import StacksFrontier.AlgebraicGeometry.Spaces.ChowLemma.DenseOpenAgreement
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.NormalizationDescent
import StacksFrontier.AlgebraicGeometry.FunctionField.ProductFunctionField
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.GenericallyFiniteDominant
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.FunctionFieldMap
import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeOfCurve

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.TAlbR7A13b

open Stacks.Hilbert

section Hilb

variable {S : Scheme.{u}} (X : Over S) [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {H : Over S} (hH : RepresentsHilbertFunctorOfRank X H (1 + 1))

/-- `Hilb¹_{X/S} = X`. -/
abbrev hilbOne : RepresentsHilbertFunctorOfRank X X 1 :=
  Deuring.Geom.Abel.Hilb.representsSelf X rfl

/-- Point addition `X ⨯ X ⟶ Hilb²_{X/S}`, `(x, y) ↦ [x] + [y]`. -/
def add2 : X ⨯ X ⟶ H := addPoint (hilbOne X) hH

theorem add2_family_ideal {T : Over S} (x y : T ⟶ X) :
    (hH.family (prod.lift x y ≫ add2 X hH)).ideal = pointIdeal X T x * pointIdeal X T y := by
  rw [add2, isPointAddition_addPoint (hilbOne X) hH T (prod.lift x y), prod.lift_fst,
    prod.lift_snd]
  rfl

theorem add2_comm {T : Over S} (x y : T ⟶ X) :
    prod.lift x y ≫ add2 X hH = prod.lift y x ≫ add2 X hH := by
  apply hH.family.injective
  apply HilbertFamily.ext
  rw [add2_family_ideal, add2_family_ideal, mul_comm]

/-- **Point addition is finite locally free of rank `2`** (Stacks 0B9G). -/
theorem isFiniteLocallyFreeOfRank_add2 :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank (add2 X hH).left 2 :=
  (isPointAddition_addPoint (hilbOne X) hH).isFiniteLocallyFreeOfRank_left

end Hilb

section Sum

open TAlbR3A13b

variable {k : Type u} [Field k] (X : Over (Spec (.of k))) [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  {H : Over (Spec (.of k))} (hH : RepresentsHilbertFunctorOfRank X H (1 + 1))

/-- The comparison `X ⊗ X ⟶ X ⨯ X` between the two products. -/
abbrev toProd : X ⊗ X ⟶ X ⨯ X := prod.lift (fst X X) (snd X X)

instance isIso_toProd : IsIso (toProd X) :=
  ⟨⟨lift prod.fst prod.snd, by ext <;> simp, by ext <;> simp⟩⟩

instance isIso_toProd_left : IsIso (toProd X).left :=
  inferInstanceAs (IsIso ((Over.forget _).map (toProd X)))

/-- **The symmetric sum `X × X ⟶ Hilb²_{X/k}`**, `(x, y) ↦ [x] + [y]`. -/
def sumH : X ⊗ X ⟶ H := toProd X ≫ add2 X hH

theorem swap_comp_sumH : swap X ≫ sumH X hH = sumH X hH := by
  show swap X ≫ (toProd X ≫ add2 X hH) = toProd X ≫ add2 X hH
  rw [← Category.assoc]
  have : swap X ≫ toProd X = prod.lift (snd X X) (fst X X) := by
    ext <;> simp
  rw [this, add2_comm]

theorem isFiniteLocallyFreeOfRank_sumH :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank (sumH X hH).left 2 := by
  have h := Stacks.Morphisms.isFiniteLocallyFreeOfRank_precomp (asIso (toProd X).left)
    (add2 X hH).left (isFiniteLocallyFreeOfRank_add2 X hH)
  rwa [asIso_hom, ← Over.comp_left] at h

instance isFinite_sumH : IsFinite (sumH X hH).left :=
  ((Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mp
    (@Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ _ _ 2
      (isFiniteLocallyFreeOfRank_sumH X hH))).1

/-- A finite locally free morphism of positive rank is surjective (copy of
`Stacks.Hilbert.Curve.surjective_of_isFiniteLocallyFreeOfRank_succ`). -/
theorem surjective_of_flf_succ {Y Z : Scheme.{u}} (g : Y ⟶ Z) {d : ℕ}
    [Stacks.Morphisms.IsFiniteLocallyFreeOfRank g (d + 1)] : Surjective g := by
  have h := (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
    g).mp (Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree g (d + 1))
  have : IsFinite g := h.1
  have : Flat g := h.2.1
  refine g.one_le_finrank_iff_surjective.mp fun y ↦ ?_
  have hfr : Scheme.Hom.finrank g y = d + 1 :=
    (Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq g (d + 1)).mp
      inferInstance y
  show 1 ≤ Scheme.Hom.finrank g y
  omega

instance surjective_sumH : Surjective (sumH X hH).left :=
  have := isFiniteLocallyFreeOfRank_sumH X hH
  surjective_of_flf_succ (d := 1) _

instance locallyOfFiniteType_sumH : LocallyOfFiniteType (sumH X hH).left :=
  ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mp (isFinite_sumH X hH)).2

/-- **The symmetric sum has degree `2`.** -/
theorem degreeOver_sumH [IsIntegral (X ⊗ X).left] [IsIntegral H.left] :
    degreeOver (sumH X hH).left = 2 :=
  have := isFiniteLocallyFreeOfRank_sumH X hH
  (Stacks.Morphisms.eq_degreeOver_of_isFiniteLocallyFreeOfRank _ 2).symm

/-- **`K(Hilb²) = K(X × X)^{S₂}`** through the symmetric sum, provided the swap acts
non-trivially on `K(X × X)`. -/
theorem range_sumH_eq_fixed [IsIntegral (X ⊗ X).left] [IsIntegral H.left]
    (hnt : ∃ x, dominantFunctionFieldMap (swap X).left x ≠ x) :
    Set.range (dominantFunctionFieldMap (sumH X hH).left) =
      {x | dominantFunctionFieldMap (swap X).left x = x} :=
  range_dominantFunctionFieldMap_eq_fixed (sumH X hH).left (swap X).left
    (by rw [← Over.comp_left, swap_comp_sumH])
    (by rw [← Over.comp_left, swap_swap]; rfl) hnt (degreeOver_sumH X hH)

end Sum

section SwapNontrivial

open TAlbR3A13b TensorProduct

/-- The two spellings of the extension of function fields agree. -/
theorem dominantFunctionFieldMap_eq_functionFieldMap {Z W : Scheme.{u}} (g : Z ⟶ W)
    [IsIntegral Z] [IsIntegral W] [IsDominant g] :
    dominantFunctionFieldMap g = AlgebraicGeometry.functionFieldMap g := by
  have key : ∀ (z : W) (h : g.base (genericPoint Z) = z),
      (h ▸ g.stalkMap (genericPoint Z)).hom =
        ((W.presheaf.stalkCongr (Inseparable.of_eq h.symm)).hom ≫
          g.stalkMap (genericPoint Z)).hom := by
    intro z h
    cases h
    simp [TopCat.Presheaf.stalkCongr_hom]
  exact key _ _

variable {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [IsIntegral Y]

/-- **A curve has a non-constant rational function.** -/
theorem exists_nonconstant [LocallyOfFiniteType p] (hdim : topologicalKrullDim Y = 1) :
    ∃ t : Y.functionField, ∀ r : k, (stalkAlgebraOver k p (genericPoint Y)).algebraMap r ≠ t := by
  by_contra hcon
  push_neg at hcon
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (Spec (.of k)))
  have : Surjective p := ⟨fun x => ⟨genericPoint Y, Subsingleton.elim _ _⟩⟩
  letI := (dominantFunctionFieldMap p).toAlgebra
  have hmem : ∀ t : Y.functionField, t ∈ Set.range (dominantFunctionFieldMap p) := by
    intro t
    obtain ⟨r, rfl⟩ := hcon t
    have : Nonempty (p ⁻¹ᵁ (⊤ : (Spec (.of k)).Opens)) := ⟨⟨genericPoint Y, trivial⟩⟩
    have : Nonempty (⊤ : (Spec (.of k)).Opens) := ⟨⟨p (genericPoint Y), trivial⟩⟩
    refine ⟨((Spec (.of k)).germToFunctionField ⊤).hom ((Scheme.ΓSpecIso (.of k)).inv r), ?_⟩
    rw [dominantFunctionFieldMap_germToFunctionField_of_mem p (genericPoint Y) ⊤ trivial
      (p ⁻¹ᵁ ⊤) trivial le_rfl, ← Scheme.Hom.app_eq_appLE]
    rfl
  have halg : Algebra.IsAlgebraic (Spec (.of k)).functionField Y.functionField := ⟨fun t => by
    obtain ⟨a, ha⟩ := hmem t
    rw [← ha]
    exact isAlgebraic_algebraMap a⟩
  have htr : Algebra.trdeg (Spec (.of k)).functionField Y.functionField = 0 :=
    trdeg_eq_zero_iff.mpr halg
  have hall := eq_genericPoint_of_trdeg_functionField_eq_zero p htr
  have : Subsingleton Y := ⟨fun a b => by
    rw [hall a (Subsingleton.elim _ _), hall b (Subsingleton.elim _ _)]⟩
  have h0 := topologicalKrullDim_zero_of_discreteTopology Y
  rw [hdim] at h0
  exact absurd h0 (by decide)

variable [IsAlgClosed k]

/-- `t ⊗ 1 ≠ 1 ⊗ t` for `t ∉ k`. -/
theorem tmul_one_ne_one_tmul {K : Type u} [Field K] [Algebra k K] (t : K)
    (ht : ∀ r : k, algebraMap k K r ≠ t) : t ⊗ₜ[k] (1 : K) ≠ (1 : K) ⊗ₜ[k] t := by
  intro h
  let P : Submodule k K := Submodule.span k {1}
  have htP : t ∉ P := by
    intro hm
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
    exact ht a (by rw [Algebra.algebraMap_eq_smul_one, ha])
  obtain ⟨φ, hφt, hφP⟩ := Submodule.exists_dual_map_eq_bot_of_notMem htP inferInstance
  have hφ1 : φ 1 = 0 := by
    have : φ 1 ∈ P.map φ := Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self 1)
    rwa [hφP, Submodule.mem_bot] at this
  have := congrArg ((TensorProduct.rid k K).toLinearMap ∘ₗ LinearMap.lTensor K φ) h
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul, hφ1, zero_smul] at this
  exact hφt (by simpa using this.symm)

/-- **The swap acts non-trivially on `K(X × X)`** for a curve `X` over an algebraically closed
field. -/
theorem exists_swap_ne (C : Over (Spec (.of k))) [IsIntegral C.left] [LocallyOfFiniteType C.hom]
    (hdim : topologicalKrullDim C.left = 1) :
    haveI : IsIntegral (C ⊗ C).left :=
      IsIntegral.pullback_of_isAlgClosed k C.hom C.hom
    ∃ x, dominantFunctionFieldMap (swap C).left x ≠ x := by
  haveI : IsIntegral (C ⊗ C).left := IsIntegral.pullback_of_isAlgClosed k C.hom C.hom
  have : Surjective (fst C C).left := by
    have h : (lift (𝟙 C) (𝟙 C)).left ≫ (fst C C).left = 𝟙 _ := by
      rw [← Over.comp_left, lift_fst]; rfl
    have : Surjective ((lift (𝟙 C) (𝟙 C)).left ≫ (fst C C).left) := by rw [h]; infer_instance
    exact Surjective.of_comp (lift (𝟙 C) (𝟙 C)).left (fst C C).left
  have : Surjective (snd C C).left := by
    have h : (lift (𝟙 C) (𝟙 C)).left ≫ (snd C C).left = 𝟙 _ := by
      rw [← Over.comp_left, lift_snd]; rfl
    have : Surjective ((lift (𝟙 C) (𝟙 C)).left ≫ (snd C C).left) := by rw [h]; infer_instance
    exact Surjective.of_comp (lift (𝟙 C) (𝟙 C)).left (snd C C).left
  obtain ⟨t, ht⟩ := exists_nonconstant C.hom hdim
  letI := stalkAlgebraOver k C.hom (genericPoint C.left)
  have hinj : Function.Injective (functionFieldTensorToPullback k C.hom C.hom) := by
    letI := (functionFieldTensorToPullback k C.hom C.hom).toAlgebra
    haveI := isFractionRing_functionFieldTensorToPullback k C.hom C.hom
    haveI := isDomain_functionField_tensorProduct k C.hom C.hom
    exact IsFractionRing.injective (C.left.functionField ⊗[k] C.left.functionField)
      (pullback C.hom C.hom).functionField
  have hne : AlgebraicGeometry.functionFieldMap (pullback.fst C.hom C.hom) t ≠
      AlgebraicGeometry.functionFieldMap (pullback.snd C.hom C.hom) t := by
    intro h
    apply tmul_one_ne_one_tmul t ht
    apply hinj
    rw [functionFieldTensorToPullback_tmul, functionFieldTensorToPullback_tmul, map_one, map_one,
      mul_one, one_mul, h]
  refine ⟨dominantFunctionFieldMap (fst C C).left t, fun h => hne ?_⟩
  have hcomp : (swap C).left ≫ (fst C C).left = (snd C C).left := by
    rw [← Over.comp_left, lift_fst]
  have h2 := (Stacks.Chow.dominantFunctionFieldMap_comp (swap C).left (fst C C).left).symm.trans
    (TAlbR3A13b.dominantFunctionFieldMap_congr hcomp)
  have h3 := RingHom.congr_fun h2 t
  rw [RingHom.comp_apply, h] at h3
  rw [← dominantFunctionFieldMap_eq_functionFieldMap, ← dominantFunctionFieldMap_eq_functionFieldMap]
  exact h3

end SwapNontrivial

section Abstract

open Opposite

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type (u + 1)} (Q F : Subfunctor G)
  {Pd W : BigFppfOver B S hS} (RQ : Q.toFunctor.RepresentableBy Pd)
  (RF : F.toFunctor.RepresentableBy W) (U : Pd.left.obj.Opens)
  (hU : ∀ {T : BigFppfOver B S hS} (m : T ⟶ Pd),
    (RQ.homEquiv m).1 ∈ F.obj (op T) ↔
      ∀ t, (BigFppfOver.toScheme B S hS).map m t ∈ U)
  (j : W ⟶ Pd) (hj : (RQ.homEquiv j).1 = (RF.homEquiv (𝟙 W)).1)

private theorem opens_ι_apply_mem' {Y : Scheme.{u}} (V : Y.Opens) (t : V) : V.ι t ∈ V := by
  have h : V.ι t ∈ Set.range V.ι := Set.mem_range_self _
  rwa [Scheme.Opens.range_ι] at h

include hU hj in
/-- Two representing objects of one subfunctor are identified (vendored from
`Stacks.AbelMap.exists_isIso_comp_openSubHom`, whose module does not build here). -/
theorem exists_isIso_comp_openSubHom' :
    ∃ a : W ⟶ BigFppfOver.openSubObj B S hS Pd U,
      IsIso a ∧ a ≫ BigFppfOver.openSubHom B S hS Pd U = j := by
  have hjU : Set.range ⇑((BigFppfOver.toScheme B S hS).map j) ⊆ (U : Set Pd.left.obj) := by
    rintro _ ⟨t, rfl⟩
    exact (hU j).1 (hj ▸ (RF.homEquiv (𝟙 W)).2) t
  let ιU := BigFppfOver.openSubHom B S hS Pd U
  let a := AlgebraicGeometry.Space.openSubObjLift B S hS Pd U j hjU
  have ha : a ≫ ιU = j := AlgebraicGeometry.Space.openSubObjLift_comp_openSubHom B S hS Pd U j hjU
  have hιU : (RQ.homEquiv ιU).1 ∈ F.obj (op (BigFppfOver.openSubObj B S hS Pd U)) := by
    refine (hU ιU).2 fun t => ?_
    rw [AlgebraicGeometry.Space.openSubHom_toScheme]
    exact opens_ι_apply_mem' U t
  let b : BigFppfOver.openSubObj B S hS Pd U ⟶ W := RF.homEquiv.symm ⟨_, hιU⟩
  have hb : (RF.homEquiv b).1 = (RQ.homEquiv ιU).1 :=
    congrArg Subtype.val (RF.homEquiv.apply_symm_apply ⟨_, hιU⟩)
  have hmono : Mono ιU := AlgebraicGeometry.Space.mono_openSubHom B S hS Pd U
  have h1 : b ≫ a = 𝟙 _ := by
    rw [← cancel_mono ιU, Category.assoc, ha, Category.id_comp]
    apply RQ.homEquiv.injective
    apply Subtype.ext
    rw [RQ.homEquiv_comp, ← hb]
    show G.map b.op (RQ.homEquiv j).1 = _
    rw [hj, ← Category.comp_id b, RF.homEquiv_comp]
    rfl
  have h2 : a ≫ b = 𝟙 _ := by
    apply RF.homEquiv.injective
    apply Subtype.ext
    rw [RF.homEquiv_comp]
    show G.map a.op (RF.homEquiv b).1 = _
    rw [hb, ← hj, ← ha]
    rw [RQ.homEquiv_comp]
    rfl
  exact ⟨a, ⟨b, h2, h1⟩, ha⟩

end Abstract

section Birational

open Stacks.PicardFunctor Stacks.PicardCurve Stacks.AbelMap Opposite TopologicalSpace

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 _)
  [(picardFunctor B hX hk f).IsRepresentable]

/-- `γ_d : Hilb^d_{X/k} ⟶ Pic^d_{X/k}` (the Abel map, built from the Stacks modules that compile
under this Mathlib; same as `Stacks.AbelMap.curveAbelMap`). -/
abbrev gam {d : ℕ} (H : BigFppfOver B (Spec (.of k)) hk)
    (hH : RepresentsHilbertFunctorOfRank (Over.mk (B.inclusion.map f))
      (Over.mk (B.inclusion.map H.hom)) d) :
    H ⟶ picardSchemeDegreeComponent B hX hk f σ hσ (d : ℤ) :=
  abelMap B hX hk f (isDegreeComponent_curveDegreeSubfunctor B hX hk f σ hσ d) H hH
    (degreeComponentRepresentableBy B hX hk f σ hσ d)


section Genus

variable (H : BigFppfOver B (Spec (.of k)) hk)
  (hH : RepresentsHilbertFunctorOfRank (Over.mk (B.inclusion.map f))
    (Over.mk (B.inclusion.map H.hom)) (genus (B.inclusion.map f)))

/-- **`γ_g` is an open immersion on `W ⊂ Hilb^g`** (vendored from
`Stacks.AbelMap.isOpenImmersion_normalizedOpen_ι_comp_curveAbelMap`). -/
theorem isOpenImmersion_normalizedOpen_ι_comp_gam :
    IsOpenImmersion ((normalizedOpen B hX hk f σ hσ H hH).ι ≫
      B.inclusion.map (gam B hX hk f σ hσ H hH).left) := by
  have := isSeparated_of_isCurve B hX hk f
  have := isNoetherian_of_isCurve B hX hk f
  let d : ℤ := (genus (B.inclusion.map f) : ℕ)
  let Q := curveDegreeSubfunctor B hX hk f σ hσ d
  let RQ := degreeComponentRepresentableBy B hX hk f σ hσ d
  let F := curveNormalized B hX hk f σ hσ
  let RF := normalizedRepresentableBy B hX hk f σ hσ H hH
  let Pd := picardSchemeDegreeComponent B hX hk f σ hσ d
  let ξ := (RQ.homEquiv (𝟙 Pd)).1
  let U := normalizedLocus B hX hk f σ hσ (isIso_c_of_isCurve B hX hk f σ hσ)
    (topologicalKrullDim_le_one_of_isCurve B hX hk f) Pd ξ
  let j := BigFppfOver.openSubHom B _ hk H (normalizedOpen B hX hk f σ hσ H hH) ≫
    gam B hX hk f σ hσ H hH
  have hU : ∀ {T : BigFppfOver B (Spec (.of k)) hk} (m : T ⟶ Pd),
      (RQ.homEquiv m).1 ∈ F.obj (op T) ↔
        ∀ t, (BigFppfOver.toScheme B (Spec (.of k)) hk).map m t ∈ U := by
    intro T m
    have e : (RQ.homEquiv m).1 = (picardFunctor B hX hk f).map m.op ξ := by
      rw [← Category.comp_id m, RQ.homEquiv_comp]
      rfl
    rw [e]
    exact map_mem_normalizedSubfunctor_iff B hX hk f σ hσ (isIso_c_of_isCurve B hX hk f σ hσ)
      (topologicalKrullDim_le_one_of_isCurve B hX hk f) m ξ
  have hj : (RQ.homEquiv j).1 = (RF.homEquiv (𝟙 _)).1 := by
    have h := homEquiv_comp_abelMap B hX hk f
      (isDegreeComponent_curveDegreeSubfunctor B hX hk f σ hσ _) H hH RQ
      (BigFppfOver.openSubHom B _ hk H (normalizedOpen B hX hk f σ hσ H hH))
    refine (congrArg Subtype.val h).trans ?_
    show familyClass B hX hk f _ _ = (picardFunctor B hX hk f).map
      (𝟙 _ ≫ BigFppfOver.openSubHom B _ hk H _).op (universalClass B hX hk f H hH)
    rw [Category.id_comp]
    exact familyClass_family B hX hk f H hH _
  obtain ⟨a, ha, haj⟩ := exists_isIso_comp_openSubHom' Q F RQ RF U hU j hj
  have e : (normalizedOpen B hX hk f σ hσ H hH).ι ≫
      B.inclusion.map (gam B hX hk f σ hσ H hH).left =
        (BigFppfOver.toScheme B _ hk).map a ≫ U.ι := by
    have h := congrArg (BigFppfOver.toScheme B _ hk).map haj
    rw [Functor.map_comp, Functor.map_comp, AlgebraicGeometry.Space.openSubHom_toScheme,
      AlgebraicGeometry.Space.openSubHom_toScheme] at h
    exact h.symm
  rw [e]
  infer_instance

end Genus

section Genus2

variable (H : BigFppfOver B (Spec (.of k)) hk)
  (hH : RepresentsHilbertFunctorOfRank (Over.mk (B.inclusion.map f))
    (Over.mk (B.inclusion.map H.hom)) (genus (B.inclusion.map f)))

include σ hσ in
/-- The open `W ⊂ Hilb^g` is nonempty (vendored from `Stacks.AbelMap.nonempty_normalizedOpen`). -/
theorem nonempty_normalizedOpen' (htw : TwistToNormalized B hX hk f) :
    ((normalizedOpen B hX hk f σ hσ H hH : Set H.left.obj)).Nonempty := by
  let T := baseObj B hk
  obtain ⟨t⟩ : Nonempty ((BigFppfOver.toScheme B _ hk).obj T) :=
    inferInstanceAs (Nonempty (Spec (.of k)))
  obtain ⟨g, hg⟩ := exists_translate_mem_curveNormalizedLocus B hX hk f σ hσ htw T 0 t
  have hsub : Subsingleton ((BigFppfOver.toScheme B _ hk).obj T) :=
    inferInstanceAs (Subsingleton (Spec (.of k)))
  have hmem : (translate B hX hk f g).hom.app (op T) 0 ∈
      (curveNormalized B hX hk f σ hσ).obj (op T) := fun t' => by
    rwa [Subsingleton.elim t' t]
  let m := (normalizedRepresentableBy B hX hk f σ hσ H hH).homEquiv.symm ⟨_, hmem⟩
  refine ⟨(normalizedOpen B hX hk f σ hσ H hH).ι ((BigFppfOver.toScheme B _ hk).map m t), ?_⟩
  exact opens_ι_apply_mem' _ _

/-- **`γ_g : Hilb^g_{X/k} ⟶ Pic^g_{X/k}` is birational** ([Stacks, Tag 0BA0] (6)),
unconditionally over a separably closed field. -/
theorem isBirational_gam [IsSepClosed k] :
    IsBirational (B.inclusion.map (gam B hX hk f σ hσ H hH).left) := by
  have htw := twistToNormalized_of_isSepClosed_of_isProjectiveVariety B hX hk f
  have hgeo := (Stacks.Hilbert.isVariety_and_topologicalKrullDim_of_isCurve k
    (B.inclusion.map f) _ _ hH).1
  have : IsIntegral (B.inclusion.obj H.left) := hgeo.toIsIntegral
  have : IrreducibleSpace (B.inclusion.obj (picardSchemeDegreeComponent B hX hk f σ hσ
      (genus (B.inclusion.map f) : ℕ)).left) :=
    Function.Surjective.irreducibleSpace
      (B.inclusion.map (gam B hX hk f σ hσ H hH).left).continuous
      (surjective_abelMap B hX hk f σ hσ
        (isDegreeComponent_curveDegreeSubfunctor B hX hk f σ hσ _) H hH
        (degreeComponentRepresentableBy B hX hk f σ hσ _) le_rfl).surj
  obtain ⟨w, hw⟩ := nonempty_normalizedOpen' B hX hk f σ hσ H hH htw
  have : Nonempty (normalizedOpen B hX hk f σ hσ H hH) := ⟨⟨w, hw⟩⟩
  have := isOpenImmersion_normalizedOpen_ι_comp_gam B hX hk f σ hσ H hH
  exact AlgebraicGeometry.isBirational_of_isOpenImmersion_ι_comp _
    (normalizedOpen B hX hk f σ hσ H hH)

end Genus2

theorem isBirational_gam_of_eq [IsSepClosed k] {d : ℕ} (hd : genus (B.inclusion.map f) = d)
    (H : BigFppfOver B (Spec (.of k)) hk)
    (hH : RepresentsHilbertFunctorOfRank (Over.mk (B.inclusion.map f))
      (Over.mk (B.inclusion.map H.hom)) d) :
    IsBirational (B.inclusion.map (gam B hX hk f σ hσ H hH).left) := by
  subst hd
  exact isBirational_gam B hX hk f σ hσ H hH

theorem picardHomEquiv_comp_gam {d : ℕ} (H : BigFppfOver B (Spec (.of k)) hk)
    (hH : RepresentsHilbertFunctorOfRank (Over.mk (B.inclusion.map f))
      (Over.mk (B.inclusion.map H.hom)) d) {T : BigFppfOver B (Spec (.of k)) hk} (t : T ⟶ H) :
    picardHomEquiv B hX hk f (t ≫ gam B hX hk f σ hσ H hH ≫
        picardSchemeDegreeComponentι B hX hk f σ hσ d) =
      (toPicardFunctor B hX hk f).app (op T) (hH.family (testMap B hk t)).picardClass := by
  rw [← Category.assoc]
  exact congrArg Subtype.val (homEquiv_comp_abelMap B hX hk f
    (isDegreeComponent_curveDegreeSubfunctor B hX hk f σ hσ d) H hH
    (degreeComponentRepresentableBy B hX hk f σ hσ d) t)

end Birational

section Factor

open Stacks.PicardFunctor Stacks.PicardCurve Stacks.AbelMap Opposite TAlbR2A13a TAlbR3A13b

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 _)
  [(picardFunctor B hX hk f).IsRepresentable]

instance isSeparated_curveOver : IsSeparated (curveOver B hX hk f).hom :=
  inferInstanceAs (IsSeparated (B.inclusion.map f))

instance smoothOfRelativeDimension_curveOver :
    SmoothOfRelativeDimension 1 (curveOver B hX hk f).hom :=
  Stacks.Hilbert.smoothOfRelativeDimension_one_of_isCurve (B.inclusion.map f)

instance isProper_curveSq : IsProper (curveOver B hX hk f ⊗ curveOver B hX hk f).hom := by
  change IsProper (pullback.fst (B.inclusion.map f) (B.inclusion.map f) ≫ B.inclusion.map f)
  infer_instance

/-- `X ×_k X` as a test scheme of the site. -/
abbrev sqObj : BigFppfOver B (Spec (.of k)) hk :=
  Over.mk (ObjectProperty.homMk
    (X := B.obj (contains_of_isProper B hk (curveOver B hX hk f ⊗ curveOver B hX hk f).hom))
    (Y := B.obj hk) (curveOver B hX hk f ⊗ curveOver B hX hk f).hom)

/-- The class `[c₀]` over the base. -/
abbrev pointClass : (picardFunctor B hX hk f).obj (op (baseObj B hk)) :=
  familyClass B hX hk f (baseObj B hk)
    (ptFam B hX hk f (baseObj B hk) (testMap B hk (Deuring.Geom.Abel.basePt B hX hk f σ hσ)))

theorem mem_neg_two :
    -(pointClass B hX hk f σ hσ + pointClass B hX hk f σ hσ) ∈
      (curveDegreeSubfunctor B hX hk f σ hσ (-2)).obj (op (baseObj B hk)) := by
  intro t
  have h1 : fibreDegree B hX hk f σ hσ (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ)
      (baseObj B hk) (pointClass B hX hk f σ hσ) t = 1 :=
    curveFibreDegree_ptFam B hX hk f σ hσ (baseObj B hk)
      (testMap B hk (Deuring.Geom.Abel.basePt B hX hk f σ hσ)) t
  have hz := fibreDegree_add B hX hk f σ hσ (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ)
    (baseObj B hk) 0 0 t
  rw [add_zero] at hz
  have h0 := fibreDegree_add B hX hk f σ hσ (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ)
    (baseObj B hk) (-(pointClass B hX hk f σ hσ + pointClass B hX hk f σ hσ))
    (pointClass B hX hk f σ hσ + pointClass B hX hk f σ hσ) t
  rw [neg_add_cancel, fibreDegree_add, h1] at h0
  show fibreDegree B hX hk f σ hσ (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ)
    (baseObj B hk) _ t = -2
  linarith

/-- **Translation `Pic² ≅ Pic⁰`** by `−2[c₀]`. -/
abbrev transl : picardSchemeDegreeComponent B hX hk f σ hσ ((1 + 1 : ℕ) : ℤ) ≅
    picardSchemeDegreeComponent B hX hk f σ hσ 0 :=
  picardSchemeDegreeComponentTranslate B hX hk f σ hσ _ (mem_neg_two B hX hk f σ hσ)
    ((1 + 1 : ℕ) : ℤ) 0
    (by norm_num)

theorem picardHomEquiv_transl {T : BigFppfOver B (Spec (.of k)) hk}
    (ψ : T ⟶ picardSchemeDegreeComponent B hX hk f σ hσ ((1 + 1 : ℕ) : ℤ)) :
    picardHomEquiv B hX hk f ((ψ ≫ (transl B hX hk f σ hσ).hom) ≫
        picardSchemeDegreeComponentι B hX hk f σ hσ 0) =
      restrictBase B hX hk f (-(pointClass B hX hk f σ hσ + pointClass B hX hk f σ hσ)) T +
        picardHomEquiv B hX hk f (ψ ≫ picardSchemeDegreeComponentι B hX hk f σ hσ _) := by
  set R2 := degreeComponentRepresentableBy B hX hk f σ hσ ((1 + 1 : ℕ) : ℤ)
  set R0' := (degreeComponentRepresentableBy B hX hk f σ hσ 0).ofIso
    (degreeTranslateIso B hX hk f σ hσ _ (mem_neg_two B hX hk f σ hσ) ((1 + 1 : ℕ) : ℤ) 0
      (by norm_num)).symm
  have hτ : (transl B hX hk f σ hσ).hom = R0'.homEquiv.symm (R2.homEquiv (𝟙 _)) := rfl
  have key : R0'.homEquiv (ψ ≫ (transl B hX hk f σ hσ).hom) = R2.homEquiv ψ := by
    rw [R0'.homEquiv_comp, hτ, Equiv.apply_symm_apply, ← R2.homEquiv_comp, Category.comp_id]
  have k1 := congrArg Subtype.val key
  change -restrictBase B hX hk f (-(pointClass B hX hk f σ hσ + pointClass B hX hk f σ hσ)) T +
    picardHomEquiv B hX hk f ((ψ ≫ (transl B hX hk f σ hσ).hom) ≫
      picardSchemeDegreeComponentι B hX hk f σ hσ 0) =
    picardHomEquiv B hX hk f (ψ ≫ picardSchemeDegreeComponentι B hX hk f σ hσ _) at k1
  rw [← k1]
  abel

variable (H : BigFppfOver B (Spec (.of k)) hk)
  (hH : RepresentsHilbertFunctorOfRank (Over.mk (B.inclusion.map f))
    (Over.mk (B.inclusion.map H.hom)) (1 + 1))

/-- `β = τ ∘ γ₂ : Hilb²_{X/k} ⟶ Pic²_{X/k} ≅ J`. -/
abbrev beta : (Over.mk (B.inclusion.map H.hom) : Over (Spec (.of k))) ⟶
    (jacobianGrp B hX hk f σ hσ).X :=
  (Over.post (X := B.obj hk) B.inclusion).map
    (gam B hX hk f σ hσ H hH ≫ (transl B hX hk f σ hσ).hom)

/-- The Abel sum `Σ : X × X ⟶ J`, `(x, y) ↦ aj(x) · aj(y)`. -/
abbrev sumAbel : curveOver B hX hk f ⊗ curveOver B hX hk f ⟶ (jacobianGrp B hX hk f σ hσ).X :=
  (fst (curveOver B hX hk f) (curveOver B hX hk f) ≫ abelJacobi B hX hk f σ hσ) *
    (snd (curveOver B hX hk f) (curveOver B hX hk f) ≫ abelJacobi B hX hk f σ hσ)

theorem restrictBase_add' (g g' : (picardFunctor B hX hk f).obj (op (baseObj B hk)))
    (T : BigFppfOver B (Spec (.of k)) hk) :
    restrictBase B hX hk f (g + g') T = restrictBase B hX hk f g T + restrictBase B hX hk f g' T :=
  picardFunctor_map_add B hX hk f _ g g'

theorem restrictBase_neg' (g : (picardFunctor B hX hk f).obj (op (baseObj B hk)))
    (T : BigFppfOver B (Spec (.of k)) hk) :
    restrictBase B hX hk f (-g) T = -restrictBase B hX hk f g T :=
  map_neg (AddMonoidHom.mk' ((picardFunctor B hX hk f).map (toBaseObj B hk T).op)
    (picardFunctor_map_add B hX hk f _)) g

theorem familyClass_constantPoint (T : BigFppfOver B (Spec (.of k)) hk)
    (m : T ⟶ curveObj B hX hk f) :
    familyClass B hX hk f T (ptFam B hX hk f T (testMap B hk m ≫ constantPoint B hX hk f σ hσ)) =
      restrictBase B hX hk f (pointClass B hX hk f σ hσ) T := by
  have h1 : testMap B hk m ≫ constantPoint B hX hk f σ hσ =
      testMap B hk (toBaseObj B hk T) ≫
        testMap B hk (Deuring.Geom.Abel.basePt B hX hk f σ hσ) := by
    apply Over.OverMorphism.ext
    show B.inclusion.map m.left ≫ B.inclusion.map f ≫ σ =
      B.inclusion.map T.hom ≫ B.inclusion.map (B.inclusion.preimage (X := B.obj hk) (Y := B.obj hX) σ)
    rw [Functor.map_preimage, ← Category.assoc, ← Functor.map_comp,
      show m.left ≫ f = T.hom from Over.w m]
  rw [h1]
  show (toPicardFunctor B hX hk f).app (op T) (ptFam B hX hk f T _).picardClass = _
  rw [← picardMap_ptFam, toPicardFunctor_app_naturality]
  rfl

theorem familyClass_add2 (T : BigFppfOver B (Spec (.of k)) hk)
    (x y : (Over.mk (B.inclusion.map T.hom) : Over (Spec (.of k))) ⟶ curveOver B hX hk f) :
    familyClass B hX hk f T (hH.family (prod.lift x y ≫ add2 _ hH)) =
      familyClass B hX hk f T (ptFam B hX hk f T x) +
        familyClass B hX hk f T (ptFam B hX hk f T y) := by
  have hid : (hH.family (prod.lift x y ≫ add2 _ hH)).ideal =
      ((ptFam B hX hk f T x).add (ptFam B hX hk f T y)).ideal :=
    add2_family_ideal _ hH x y
  have hpc : (hH.family (prod.lift x y ≫ add2 _ hH)).picardClass =
      abelClass ((ptFam B hX hk f T x).add (ptFam B hX hk f T y)) :=
    Stacks.Divisors.picardClass_congr hid
  rw [abelClass_add] at hpc
  show (toPicardFunctor B hX hk f).app (op T) _ = _
  rw [hpc, ← toPicardFunctorHom_apply, map_add]
  rfl

/-- **The Abel sum factors through `Hilb²`**: `Σ = β ∘ (x, y) ↦ [x] + [y]`. -/
theorem sumAbel_eq : sumAbel B hX hk f σ hσ = sumH _ hH ≫ beta B hX hk f σ hσ H hH := by
  let hF := fullyFaithful_overPost_bigFppfInclusion B (Spec (.of k)) hk
  let T := sqObj B hX hk f
  let m₁ : T ⟶ curveObj B hX hk f := hF.preimage (fst _ _)
  let m₂ : T ⟶ curveObj B hX hk f := hF.preimage (snd _ _)
  let φs : T ⟶ H := hF.preimage (sumH _ hH)
  have e₁ : (Over.post (X := B.obj hk) B.inclusion).map m₁ = fst _ _ := hF.map_preimage _
  have e₂ : (Over.post (X := B.obj hk) B.inclusion).map m₂ = snd _ _ := hF.map_preimage _
  have eφ : (Over.post (X := B.obj hk) B.inclusion).map φs = sumH _ hH := hF.map_preimage _
  have hφ : testMap B hk φs =
      prod.lift (testMap B hk m₁ : _ ⟶ curveOver B hX hk f)
        (testMap B hk m₂ : _ ⟶ curveOver B hX hk f) ≫ add2 (curveOver B hX hk f) hH := by
    show (Over.post (X := B.obj hk) B.inclusion).map φs =
      prod.lift ((Over.post (X := B.obj hk) B.inclusion).map m₁ : _ ⟶ curveOver B hX hk f)
        ((Over.post (X := B.obj hk) B.inclusion).map m₂ : _ ⟶ curveOver B hX hk f) ≫
          add2 (curveOver B hX hk f) hH
    rw [eφ, e₁, e₂]
    rfl
  have hR : sumH _ hH ≫ beta B hX hk f σ hσ H hH = (Over.post (X := B.obj hk) B.inclusion).map
      (φs ≫ gam B hX hk f σ hσ H hH ≫ (transl B hX hk f σ hσ).hom) := by
    rw [Functor.map_comp, eφ]
    rfl
  rw [hR]
  apply Additive.ofMul.injective
  apply (jacobianHomAddEquiv B hX hk f σ hσ T).injective
  apply Subtype.ext
  have h1 := jacobianHomAddEquiv_comp_abelJacobi_ptFam B hX hk f σ hσ m₁
  have h2 := jacobianHomAddEquiv_comp_abelJacobi_ptFam B hX hk f σ hσ m₂
  rw [familyClass_constantPoint] at h1 h2
  have hsplit : ((jacobianHomAddEquiv B hX hk f σ hσ T
        (Additive.ofMul (sumAbel B hX hk f σ hσ))) : (picardFunctor B hX hk f).obj (op T)) =
      ((jacobianHomAddEquiv B hX hk f σ hσ T
        (Additive.ofMul ((Over.post (X := B.obj hk) B.inclusion).map m₁ ≫
          abelJacobi B hX hk f σ hσ))) : (picardFunctor B hX hk f).obj (op T)) +
      ((jacobianHomAddEquiv B hX hk f σ hσ T
        (Additive.ofMul ((Over.post (X := B.obj hk) B.inclusion).map m₂ ≫
          abelJacobi B hX hk f σ hσ))) : (picardFunctor B hX hk f).obj (op T)) := by
    rw [← AddSubgroup.coe_add, ← map_add]
    exact congrArg (fun z => ((jacobianHomAddEquiv B hX hk f σ hσ T z :
      degreeZeroAddSubgroup B hX hk f σ hσ T) : (picardFunctor B hX hk f).obj (op T)))
      (by unfold sumAbel; rw [← e₁, ← e₂]; rfl)
  refine hsplit.trans ?_
  rw [h1, h2]
  change _ = picardHomEquiv B hX hk f
    ((hF.preimage ((Over.post (X := B.obj hk) B.inclusion).map
      (φs ≫ gam B hX hk f σ hσ H hH ≫ (transl B hX hk f σ hσ).hom))) ≫
        picardSchemeDegreeComponentι B hX hk f σ hσ 0)
  rw [hF.preimage_map, ← Category.assoc, picardHomEquiv_transl, Category.assoc]
  have hγ := picardHomEquiv_comp_gam B hX hk f σ hσ H hH φs
  rw [hγ, hφ]
  change _ = _ + familyClass B hX hk f T _
  rw [familyClass_add2, restrictBase_neg', restrictBase_add']
  abel

end Factor

section Final

open Stacks.PicardFunctor Stacks.PicardCurve Stacks.AbelMap Opposite TAlbR3A13b

/-- An isomorphism induces a bijection of function fields. -/
theorem bijective_dominantFunctionFieldMap_of_isIso {Y Z : Scheme.{u}} [IsIntegral Y]
    [IsIntegral Z] (g : Y ⟶ Z) [IsIso g] [IsDominant g] :
    Function.Bijective (dominantFunctionFieldMap g) := by
  have h1 := (Stacks.Chow.dominantFunctionFieldMap_comp g (inv g)).symm.trans
    ((dominantFunctionFieldMap_congr (IsIso.hom_inv_id g)).trans dominantFunctionFieldMap_id)
  have h2 := (Stacks.Chow.dominantFunctionFieldMap_comp (inv g) g).symm.trans
    ((dominantFunctionFieldMap_congr (IsIso.inv_hom_id g)).trans dominantFunctionFieldMap_id)
  refine Function.bijective_iff_has_inverse.mpr ⟨dominantFunctionFieldMap (inv g), ?_, ?_⟩
  · intro x
    exact RingHom.congr_fun h2 x
  · intro x
    exact RingHom.congr_fun h1 x

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 _)
  [(picardFunctor B hX hk f).IsRepresentable] [IsAlgClosed k]

instance isIntegral_curve : IsIntegral (curveOver B hX hk f).left :=
  Stacks.RigidifiedPicard.isIntegral_of_smooth_geometricallyIrreducible (B.inclusion.map f)

instance isIntegral_curveSq : IsIntegral (curveOver B hX hk f ⊗ curveOver B hX hk f).left :=
  IsIntegral.pullback_of_isAlgClosed k (B.inclusion.map f) (B.inclusion.map f)

theorem isIntegral_jacobian : IsIntegral (jacobianGrp B hX hk f σ hσ).X.left :=
  (isAbelianVariety_jacobian B hX hk f σ hσ).toIsProperVariety.toIsVariety.toIsIntegral

/-- A degree-two Hilbert scheme of the curve, as a test scheme of the site. -/
theorem exists_hilb2 (hg : genus (B.inclusion.map f) = 2) :
    ∃ H : BigFppfOver B (Spec (.of k)) hk,
      Nonempty (RepresentsHilbertFunctorOfRank (Over.mk (B.inclusion.map f))
        (Over.mk (B.inclusion.map H.hom)) (1 + 1)) := by
  obtain ⟨H, ⟨hH⟩⟩ := exists_hilbertScheme B hX hk f
  rw [hg] at hH
  exact ⟨H, ⟨hH⟩⟩

section Hilb2

variable (H : BigFppfOver B (Spec (.of k)) hk)
  (hH : RepresentsHilbertFunctorOfRank (Over.mk (B.inclusion.map f))
    (Over.mk (B.inclusion.map H.hom)) (1 + 1))

include hH in
theorem isIntegral_hilb2 :
    IsIntegral (Over.mk (B.inclusion.map H.hom) : Over (Spec (.of k))).left :=
  (Stacks.Hilbert.isVariety_and_topologicalKrullDim_of_isCurve k
    (B.inclusion.map f) _ _ hH).1.toIsIntegral

theorem surjective_beta (hg : genus (B.inclusion.map f) = 2) :
    Surjective (beta B hX hk f σ hσ H hH).left := by
  have h1 := surjective_abelMap B hX hk f σ hσ
    (isDegreeComponent_curveDegreeSubfunctor B hX hk f σ hσ (1 + 1)) H hH
    (degreeComponentRepresentableBy B hX hk f σ hσ _) hg.le
  have : IsIso (B.inclusion.map (transl B hX hk f σ hσ).hom.left) := by
    have : IsIso (transl B hX hk f σ hσ).hom.left :=
      inferInstanceAs (IsIso ((Over.forget _).map (transl B hX hk f σ hσ).hom))
    infer_instance
  show Surjective (B.inclusion.map (gam B hX hk f σ hσ H hH ≫ (transl B hX hk f σ hσ).hom).left)
  rw [Over.comp_left, Functor.map_comp]
  infer_instance

theorem bijective_beta (hg : genus (B.inclusion.map f) = 2) :
    haveI := isIntegral_hilb2 B hX hk f H hH
    haveI := isIntegral_jacobian B hX hk f σ hσ
    haveI := surjective_beta B hX hk f σ hσ H hH hg
    Function.Bijective (dominantFunctionFieldMap (beta B hX hk f σ hσ H hH).left) := by
  haveI := isIntegral_hilb2 B hX hk f H hH
  haveI := isIntegral_jacobian B hX hk f σ hσ
  haveI := surjective_beta B hX hk f σ hσ H hH hg
  have : IsIso (B.inclusion.map (transl B hX hk f σ hσ).hom.left) := by
    have : IsIso (transl B hX hk f σ hσ).hom.left :=
      inferInstanceAs (IsIso ((Over.forget _).map (transl B hX hk f σ hσ).hom))
    infer_instance
  have : IsIntegral (B.inclusion.obj
      (picardSchemeDegreeComponent B hX hk f σ hσ 0).left) := isIntegral_jacobian B hX hk f σ hσ
  have : IsIntegral (B.inclusion.obj
      (picardSchemeDegreeComponent B hX hk f σ hσ ((1 + 1 : ℕ) : ℤ)).left) :=
    IsIntegral.of_isIso (inv (B.inclusion.map (transl B hX hk f σ hσ).hom.left))
  have hγs := surjective_abelMap B hX hk f σ hσ
    (isDegreeComponent_curveDegreeSubfunctor B hX hk f σ hσ (1 + 1)) H hH
    (degreeComponentRepresentableBy B hX hk f σ hσ _) hg.le
  have hγ := isBirational_gam_of_eq B hX hk f σ hσ (d := 1 + 1) hg H hH
  haveI := hγs
  have : Surjective (B.inclusion.map (gam B hX hk f σ hσ H hH).left ≫
      B.inclusion.map (transl B hX hk f σ hσ).hom.left) := inferInstance
  have hdc : IsDominant (B.inclusion.map (gam B hX hk f σ hσ H hH).left ≫
      B.inclusion.map (transl B hX hk f σ hσ).hom.left) :=
    ⟨Scheme.Hom.surjective _ |>.denseRange⟩
  have e : (beta B hX hk f σ hσ H hH).left = B.inclusion.map (gam B hX hk f σ hσ H hH).left ≫
      B.inclusion.map (transl B hX hk f σ hσ).hom.left := by
    show B.inclusion.map (gam B hX hk f σ hσ H hH ≫ (transl B hX hk f σ hσ).hom).left = _
    rw [Over.comp_left, Functor.map_comp]
  have : IsIntegral (B.inclusion.obj H.left) := isIntegral_hilb2 B hX hk f H hH
  have : IsDominant (B.inclusion.map (gam B hX hk f σ hσ H hH).left) := inferInstance
  have : IsDominant (B.inclusion.map (transl B hX hk f σ hσ).hom.left) := inferInstance
  have hdb : IsDominant (beta B hX hk f σ hσ H hH).left :=
    ⟨Scheme.Hom.surjective _ |>.denseRange⟩
  rw [@dominantFunctionFieldMap_congr _ _ _ _ _ _ hdb hdc e]
  have hb : Function.Bijective ((dominantFunctionFieldMap
      (B.inclusion.map (gam B hX hk f σ hσ H hH).left)).comp
        (dominantFunctionFieldMap (B.inclusion.map (transl B hX hk f σ hσ).hom.left))) := by
    rw [RingHom.coe_comp]
    exact (Stacks.Chow.bijective_dominantFunctionFieldMap_of_isBirational _ hγ).comp
      (bijective_dominantFunctionFieldMap_of_isIso _)
  rw [← Stacks.Chow.dominantFunctionFieldMap_comp] at hb
  exact hb

end Hilb2

theorem surjective_sumAbel (hg : genus (B.inclusion.map f) = 2) :
    Surjective (sumAbel B hX hk f σ hσ).left := by
  obtain ⟨H, ⟨hH⟩⟩ := exists_hilb2 B hX hk f hg
  have := surjective_beta B hX hk f σ hσ H hH hg
  rw [sumAbel_eq B hX hk f σ hσ H hH, Over.comp_left]
  infer_instance

/-- **A13b: `K(J) = K(X × X)^{S₂}` through the Abel sum** `Σ(x, y) = aj(x) · aj(y)`, for a
smooth projective curve of genus `2` over an algebraically closed field. -/
theorem range_sumAbel_eq_swap_fixed (hg : genus (B.inclusion.map f) = 2) :
    haveI := isIntegral_jacobian B hX hk f σ hσ
    haveI := surjective_sumAbel B hX hk f σ hσ hg
    Set.range (dominantFunctionFieldMap (sumAbel B hX hk f σ hσ).left) =
      {x | dominantFunctionFieldMap (swap (curveOver B hX hk f)).left x = x} := by
  haveI := isIntegral_jacobian B hX hk f σ hσ
  haveI := surjective_sumAbel B hX hk f σ hσ hg
  obtain ⟨H, ⟨hH⟩⟩ := exists_hilb2 B hX hk f hg
  haveI := isIntegral_hilb2 B hX hk f H hH
  haveI := surjective_beta B hX hk f σ hσ H hH hg
  have e : (sumAbel B hX hk f σ hσ).left = (sumH _ hH).left ≫ (beta B hX hk f σ hσ H hH).left := by
    rw [sumAbel_eq B hX hk f σ hσ H hH, Over.comp_left]
  rw [dominantFunctionFieldMap_congr e, Stacks.Chow.dominantFunctionFieldMap_comp,
    RingHom.coe_comp, Set.range_comp, (bijective_beta B hX hk f σ hσ H hH hg).2.range_eq,
    Set.image_univ]
  haveI : LocallyOfFiniteType (curveOver B hX hk f).hom :=
    inferInstanceAs (LocallyOfFiniteType (B.inclusion.map f))
  exact range_sumH_eq_fixed _ hH (exists_swap_ne (curveOver B hX hk f)
    (IsCurve.topologicalKrullDim_eq_one (k := k) (f := B.inclusion.map f)))

end Final

end RamanujanWeil.Arith.TAlbR7A13b
