import RamanujanWeil.Arith.DeuringG7AJCore
import RamanujanWeil.Arith.DeuringG7HeisAll
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.ClassGroupPicardBaseChange
import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.JacobianPointGroup
import StacksFrontier.AlgebraicGeometry.Morphisms.ImmersionsAndAffine.Immersions

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory Opposite TopologicalSpace
open WeierstrassCurve WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj

universe u

set_option linter.unusedSectionVars false
set_option maxHeartbeats 300000

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open Stacks.Groupoids RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin
  RamanujanWeil.Ihara Stacks.EtaleCohomology Stacks.PicardFunctor
  AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.Arith.Deuring.Geom

variable {K : Type u} [Field K] [Fintype K] {W₀ : WeierstrassCurve K} [W₀.IsElliptic]

/-! ### `k̄`-points of `E_W` as closed points -/

instance isCurve_gw : IsCurve (AlgebraicClosure K) (Jac.gw W₀) :=
  isCurve_projOf_baseChange W₀ _

instance smooth_gw : Smooth (Jac.gw W₀) :=
  inferInstanceAs (Smooth (pullback.snd (projectionOf W₀)
    (Stacks.Frobenius.specAlgebraMap K (AlgebraicClosure K))))

instance isIntegral_Ew : AlgebraicGeometry.IsIntegral (Jac.Ew W₀) :=
  (isCurve_gw (W₀ := W₀)).toIsVariety.toIsIntegral

theorem isClosedImmersion_of_section (s : Spec (.of (AlgebraicClosure K)) ⟶ Jac.Ew W₀)
    (hs : s ≫ Jac.gw W₀ = 𝟙 _) : IsClosedImmersion s :=
  isClosedImmersion_of_comp_eq_id (Jac.gw W₀) s hs

theorem range_section (s : Spec (.of (AlgebraicClosure K)) ⟶ Jac.Ew W₀) :
    Set.range s.base = {s.base (IsLocalRing.closedPoint (AlgebraicClosure K))} := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    rw [Subsingleton.elim a (IsLocalRing.closedPoint (AlgebraicClosure K))]
    rfl
  · rintro rfl
    exact ⟨_, rfl⟩

/-- The closed point of `E_W` underlying a section `s` of `E_W → Spec k̄`. -/
def secPt (s : Spec (.of (AlgebraicClosure K)) ⟶ Jac.Ew W₀) (hs : s ≫ Jac.gw W₀ = 𝟙 _) :
    closedPoints (Jac.Ew W₀) :=
  ⟨s.base (IsLocalRing.closedPoint (AlgebraicClosure K)), by
    have := isClosedImmersion_of_section s hs
    have h := s.isClosedEmbedding.isClosed_range
    rw [range_section] at h
    exact h⟩

/-- **The ideal sheaf of a section is the vanishing ideal of its closed point.** -/
theorem ker_section (s : Spec (.of (AlgebraicClosure K)) ⟶ Jac.Ew W₀)
    (hs : s ≫ Jac.gw W₀ = 𝟙 _) :
    s.ker = Scheme.IdealSheafData.vanishingIdeal
      (Closeds.closure ({(secPt s hs).1} : Set (Jac.Ew W₀))) := by
  have := isClosedImmersion_of_section s hs
  rw [ker_eq_vanishingIdeal_of_reduced_closed_immersion s]
  congr 1
  ext1
  rw [Scheme.Hom.support_ker, Closeds.coe_closure, range_section]
  rfl


/-! ### The point of `Pic⁰` of `aj(z)` -/

theorem zero_comp_gw : Jac.zeroPt W₀ ≫ Jac.gw W₀ = 𝟙 _ := pullback.lift_snd _ _ _

section Jacobian

variable (S : Jac.JacSite W₀)

/-- The test scheme `Spec k̄` of the site, with structure map `Spec(id)`. -/
abbrev T₀ : BigFppfOver S.B (Spec (.of (AlgebraicClosure K))) S.hk :=
  fieldObj S.B S.hk (AlgebraicClosure K) S.hk

theorem inclusion_map_T₀_hom : S.B.inclusion.map (T₀ S).hom = 𝟙 _ :=
  Stacks.Groupoids.specMap_algebraMap_self

theorem sec_left_comp (z : Sec W₀ S) :
    (z.left : Spec (.of (AlgebraicClosure K)) ⟶ Jac.Ew W₀) ≫ Jac.gw W₀ = 𝟙 _ := by
  have h0 := Over.w z
  simp at h0
  exact h0

/-- The section `z`, as a morphism of test schemes `Spec k̄ ⟶ E_W` of the site. -/
def mOf (z : Sec W₀ S) : T₀ S ⟶ curveObj S.B S.hX S.hk S.f :=
  Over.homMk (S.B.inclusion.preimage (X := S.B.obj S.hk) (Y := S.B.obj S.hX)
    (z.left : Spec (.of (AlgebraicClosure K)) ⟶ Jac.Ew W₀)) (by
    apply S.B.inclusion.map_injective
    rw [Functor.map_comp, Functor.map_preimage]
    exact (sec_left_comp S z).trans (inclusion_map_T₀_hom S).symm)

theorem testMap_mOf_left (z : Sec W₀ S) :
    (testMap S.B S.hk (mOf S z)).left = (z.left : Spec (.of (AlgebraicClosure K)) ⟶ Jac.Ew W₀) := by
  change S.B.inclusion.map (S.B.inclusion.preimage (X := S.B.obj S.hk) (Y := S.B.obj S.hX) _) = _
  exact Functor.map_preimage _ _

theorem post_map_mOf (z : Sec W₀ S) :
    (Over.post (X := S.B.obj S.hk) S.B.inclusion).map (mOf S z) =
      fieldStructureHom (AlgebraicClosure K) ≫ z := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left]
  change S.B.inclusion.map (S.B.inclusion.preimage (X := S.B.obj S.hk) (Y := S.B.obj S.hX) _) = _
  rw [Functor.map_preimage]
  change _ = Spec.map (CommRingCat.ofHom (algebraMap (AlgebraicClosure K) (AlgebraicClosure K))) ≫ _
  rw [Stacks.Groupoids.specMap_algebraMap_self, Category.id_comp]

theorem testMap_constPt_left :
    (testMap S.B S.hk (Abel.constPt S.B S.hX S.hk S.f (Jac.zeroPt W₀) S.o_comp (T₀ S))).left =
      Jac.zeroPt W₀ := by
  change S.B.inclusion.map ((T₀ S).hom ≫ S.B.inclusion.preimage (X := S.B.obj S.hk)
    (Y := S.B.obj S.hX) (Jac.zeroPt W₀)) = _
  rw [Functor.map_comp, Functor.map_preimage, inclusion_map_T₀_hom, Category.id_comp]

/-- **Pullback of the class of a degree-one family to `E_W`.** The family cut out on
`E_W ×_k̄ Spec k̄` by a test point `m` with underlying section `s`, pulled back along
`E_W ≅ E_W ×_k̄ Spec k̄`, has the class `𝒪(x_s)` of the closed point of `s`. -/
theorem pull_family (m : T₀ S ⟶ curveObj S.B S.hX S.hk S.f)
    (s : Spec (.of (AlgebraicClosure K)) ⟶ Jac.Ew W₀) (hs : s ≫ Jac.gw W₀ = 𝟙 _)
    (hms : (testMap S.B S.hk m).left = s) :
    haveI := isEffectiveCartierDivisor_closedPoint (Jac.gw W₀) (secPt s hs)
    Stacks.GluePicard.picardModelAddEquiv (Jac.Ew W₀).toRingedSpace
      (Stacks.Picard.schemePullbackClass (fieldSelfIso S.B S.hX S.hk S.f).inv
        ((Abel.hilbSelf S.B S.hX S.hk S.f S.genus_f).family (testMap S.B S.hk m)).picardClass) =
    divisorSchemePicardClass (Scheme.IdealSheafData.vanishingIdeal
      (Closeds.closure ({(secPt s hs).1} : Set (Jac.Ew W₀)))) := by
  set D := (Abel.hilbSelf S.B S.hX S.hk S.f S.genus_f).family (testMap S.B S.hk m) with hDdef
  haveI hD := D.isEffectiveCartierDivisor_ideal
  set e := fieldSelfIso S.B S.hX S.hk S.f with he
  have := isEffectiveCartierDivisor_closedPoint (Jac.gw W₀) (secPt s hs)
  set gph := Stacks.Hilbert.pointGraph (Over.mk (S.B.inclusion.map S.f))
    (Over.mk (S.B.inclusion.map (T₀ S).hom)) (testMap S.B S.hk m) with hgph
  have hgphc : IsClosedImmersion gph :=
    Stacks.Hilbert.isClosedImmersion_pointGraph_of_isSeparated _ _ _
  have hDgph : D.ideal = gph.ker := rfl
  have hcomap : D.ideal.comap e.inv = Scheme.IdealSheafData.vanishingIdeal
      (Closeds.closure ({(secPt s hs).1} : Set (Jac.Ew W₀))) := by
    rw [← ker_section s hs, ← hms]
    change (pullback.fst e.inv D.ideal.subschemeι).ker = _
    have h1 : pullback.fst e.inv D.ideal.subschemeι =
        pullback.snd e.inv D.ideal.subschemeι ≫ D.ideal.subschemeι ≫ e.hom := by
      rw [← Category.assoc, ← pullback.condition, Category.assoc, e.inv_hom_id,
        Category.comp_id]
    rw [h1, Scheme.Hom.ker_comp_of_isIso]
    have hiso : IsIso gph.toImage :=
      IsClosedImmersion.isIso_of_ker_eq gph gph.imageι gph.toImage (by simp)
        (by simp [Scheme.Hom.imageι])
    have h2 : (gph ≫ e.hom).ker = (D.ideal.subschemeι ≫ e.hom).ker := by
      rw [← Scheme.Hom.toImage_imageι gph, Category.assoc, Scheme.Hom.ker_comp_of_isIso]
      rfl
    rw [← h2]
    congr 1
    exact Stacks.Hilbert.pointGraph_comp_fst _ _ _
  have hne : Nonempty (baseChange S.B S.hX S.hk S.f (T₀ S)) :=
    ⟨e.inv.base (secPt s hs).1⟩
  have : AlgebraicGeometry.IsIntegral (baseChange S.B S.hX S.hk S.f (T₀ S)) :=
    isIntegral_of_isOpenImmersion e.hom
  have : AlgebraicGeometry.IsIntegral (S.B.inclusion.obj (S.B.obj S.hX)) := isIntegral_Ew
  rw [D.picardClass_eq hD]
  erw [@Stacks.Divisors.schemePullbackClass_picardClass_of_eq_comap _ _ e.inv D.ideal _ hD ‹_›
      hcomap.symm]
  exact picardModelAddEquiv_picardClass _

/-- The degree-zero class of `aj(z)` on `E_W`, `𝒪(P_z) − 𝒪(O)`. -/
theorem jacobianPoints_aj (z : Sec W₀ S) :
    haveI := isEffectiveCartierDivisor_closedPoint (Jac.gw W₀)
      (secPt (z.left : Spec (.of (AlgebraicClosure K)) ⟶ Jac.Ew W₀) (sec_left_comp S z))
    haveI := isEffectiveCartierDivisor_closedPoint (Jac.gw W₀) (secPt (Jac.zeroPt W₀) zero_comp_gw)
    (jacobianPointsAddEquiv S.B S.hX S.hk S.f (Jac.zeroPt W₀) S.o_comp
        (Jac.JacSite.topologicalKrullDim_le (W := W₀)) (Additive.ofMul (z ≫ S.aj))).1 =
      divisorSchemePicardClass (Scheme.IdealSheafData.vanishingIdeal
        (Closeds.closure ({(secPt (z.left : Spec (.of (AlgebraicClosure K)) ⟶ Jac.Ew W₀)
          (sec_left_comp S z)).1} : Set (Jac.Ew W₀)))) -
      divisorSchemePicardClass (Scheme.IdealSheafData.vanishingIdeal
        (Closeds.closure ({(secPt (Jac.zeroPt W₀) zero_comp_gw).1} : Set (Jac.Ew W₀)))) := by
  set H := Abel.hilbSelf S.B S.hX S.hk S.f S.genus_f
  set cm := (H.family (testMap S.B S.hk (mOf S z))).picardClass
  set c0 := (H.family (testMap S.B S.hk
    (Abel.constPt S.B S.hX S.hk S.f (Jac.zeroPt W₀) S.o_comp (T₀ S)))).picardClass
  set ξ := jacobianHomAddEquiv S.B S.hX S.hk S.f (Jac.zeroPt W₀) S.o_comp (T₀ S)
    (Additive.ofMul (fieldStructureHom (AlgebraicClosure K) ≫ (z ≫ S.aj)))
  have hcomp : fieldStructureHom (AlgebraicClosure K) ≫ (z ≫ S.aj) =
      (Over.post (X := S.B.obj S.hk) S.B.inclusion).map (mOf S z) ≫
        abelJacobi S.B S.hX S.hk S.f (Jac.zeroPt W₀) S.o_comp := by
    rw [post_map_mOf]
    exact (Category.assoc _ _ _).symm
  have hξ : (ξ : (picardFunctor S.B S.hX S.hk S.f).obj (op (T₀ S))) =
      toPicardFunctorHom S.B S.hX S.hk S.f (T₀ S) (cm - c0) := by
    simp only [ξ]
    erw [hcomp]
    rw [Abel.jacobianHomAddEquiv_comp_abelJacobi S.B S.hX S.hk S.f (Jac.zeroPt W₀) S.o_comp
      S.genus_f, map_sub, Abel.constClass, ← familyClass_family, ← familyClass_family]
    rfl
  change Stacks.GluePicard.picardModelAddEquiv _ (Stacks.Picard.schemePullbackClass
    (fieldSelfIso S.B S.hX S.hk S.f).inv ((Stacks.GluePicard.picardModelAddEquiv _).symm
      (picardFieldAddEquiv S.B S.hX S.hk S.f (Jac.zeroPt W₀) S.o_comp (AlgebraicClosure K) S.hk
        (ξ : (picardFunctor S.B S.hX S.hk S.f).obj (op (T₀ S)))))) = _
  rw [hξ, picardFieldAddEquiv_toPicardFunctorHom, AddEquiv.symm_apply_apply]
  change Stacks.GluePicard.picardModelAddEquiv _ (Stacks.Picard.schemePullbackClassHom
    (fieldSelfIso S.B S.hX S.hk S.f).inv (cm - c0)) = _
  rw [map_sub, map_sub]
  exact congrArg₂ (· - ·)
    (pull_family S (mOf S z) _ (sec_left_comp S z) (testMap_mOf_left S z))
    (pull_family S _ _ zero_comp_gw (testMap_constPt_left S))

end Jacobian

/-! ### The divisor-level bridge and the reduction -/

section Bridge

/-- A section `s` of `E_W → Spec k̄`, as a `k̄`-valued point of the Weierstrass scheme over `K`. -/
def fvpOf (s : Spec (.of (AlgebraicClosure K)) ⟶ Jac.Ew W₀) (hs : s ≫ Jac.gw W₀ = 𝟙 _) :
    fieldValuedPoints (projectionOf W₀) (AlgebraicClosure K) :=
  ⟨s ≫ pullback.fst _ _, by
    change s ≫ pullback.fst _ _ ≫ (Jac.Yw W₀).hom = _
    rw [pullback.condition, ← Category.assoc, hs, Category.id_comp]⟩

theorem curvePtFvp_eq (S : Jac.JacSite W₀) (z : Sec W₀ S) :
    curvePtFvp W₀ S z = fvpOf (z.left : Spec (.of (AlgebraicClosure K)) ⟶ Jac.Ew W₀)
      (sec_left_comp S z) := rfl

open scoped Classical in
/-- **The divisor-level bridge (named).** The class group of the smooth projective curve `E_W`
maps to the ideal class group of `k̄[E]`, sending the class of the closed point of a section
`s` to Mathlib's `Point.toClass` of the corresponding point `P_s` (the class of `m_{P_s}`, and
`0` at `O`). Mathematically this is restriction of divisors to the affine chart
`Spec k̄[E] = E_W ∖ O`, `∑ n_P [P] ↦ ∏_{P ≠ O} m_P^{n_P}`: it is well defined because the
divisor of `f ∈ k̄(E)^×` restricts to the factorization of the principal fractional ideal
`(f)`. It does not mention the Jacobian, the Picard functor or sheafification. -/
def ChartDivisorClass (W₀ : WeierstrassCurve K) [W₀.IsElliptic] : Prop :=
  ∃ ρ₀ : curveClassGroup (Jac.gw W₀) →+ Additive (ClassGroup (Rg (Wbar W₀))),
    ∀ (s : Spec (.of (AlgebraicClosure K)) ⟶ Jac.Ew W₀) (hs : s ≫ Jac.gw W₀ = 𝟙 _),
      ρ₀ (QuotientAddGroup.mk (Finsupp.single (secPt s hs) 1)) =
        Point.toClass (fvpEquivPoint W₀ (AlgebraicClosure K) (fvpOf s hs))

end Bridge

open scoped Classical in
theorem fvpOf_zero : fvpEquivPoint W₀ (AlgebraicClosure K) (fvpOf (Jac.zeroPt W₀) zero_comp_gw) = 0 := by
  have h : fvpOf (Jac.zeroPt W₀) zero_comp_gw = zeroFvpK W₀ (AlgebraicClosure K) :=
    Subtype.ext (pullback.lift_fst _ _ _)
  rw [h]
  have hn := zeroFvpK_not_mem W₀ (AlgebraicClosure K)
  unfold fvpEquivPoint
  rw [Equiv.trans_apply,
    Equiv.sumCompl_symm_apply_of_neg (p := fun g => fvpPt W₀ (AlgebraicClosure K) g ∈ chartOpen W₀) hn]
  rfl

/-- **`PicClassBridge` from the divisor-level bridge.** `ρ` is `J_W(k̄) ≃ Pic⁰(E_W)`
(`jacobianPointsAddEquiv`), then `Pic(E_W) ≃ Cl(E_W)` (`curveClassGroupAddEquivSchemePicard`),
then `ρ₀`. On `aj(z)` the first two give `[x_z] − [O]` (`jacobianPoints_aj`). -/
theorem picClassBridge_of_chartDivisorClass (h : ChartDivisorClass W₀) (S : Jac.JacSite W₀) :
    PicClassBridge W₀ S := by
  obtain ⟨ρ₀, hρ₀⟩ := h
  let e := curveClassGroupAddEquivSchemePicard (Jac.gw W₀)
  let J := jacobianPointsAddEquiv S.B S.hX S.hk S.f (Jac.zeroPt W₀) S.o_comp
    (Jac.JacSite.topologicalKrullDim_le (W := W₀))
  refine ⟨ρ₀.comp (e.symm.toAddMonoidHom.comp
    ((AddSubgroup.subtype _).comp J.toAddMonoidHom)), fun z => ?_⟩
  have hx : ∀ (s : Spec (.of (AlgebraicClosure K)) ⟶ Jac.Ew W₀) (hs : s ≫ Jac.gw W₀ = 𝟙 _),
      haveI := isEffectiveCartierDivisor_closedPoint (Jac.gw W₀) (secPt s hs)
      e.symm (divisorSchemePicardClass (Scheme.IdealSheafData.vanishingIdeal
        (Closeds.closure ({(secPt s hs).1} : Set (Jac.Ew W₀))))) =
        QuotientAddGroup.mk (Finsupp.single (secPt s hs) 1) := fun s hs =>
    (e.symm_apply_eq).2 (curveClassGroupAddEquivSchemePicard_single _ _).symm
  change ρ₀ (e.symm (J (Additive.ofMul (z ≫ S.aj))).1) = _
  rw [jacobianPoints_aj S z, map_sub, hx, hx, map_sub, hρ₀, hρ₀, fvpOf_zero, map_zero,
    curvePtFvp_eq S z]
  exact sub_zero _

/-- **`PicClassBridgeAll K` from the divisor-level bridge at every elliptic `W`.** -/
theorem picClassBridgeAll_of_chartDivisorClass
    (h : ∀ (W : WeierstrassCurve K) [W.IsElliptic], ChartDivisorClass W) :
    PicClassBridgeAll K :=
  fun W _ S => picClassBridge_of_chartDivisorClass (h W) S

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge
