import RamanujanWeil.Arith.TAlbR9_A10g2
import RamanujanWeil.Arith.TAlbR9_A10g1
import RamanujanWeil.Arith.TAlbR4_DiffDeg
import RamanujanWeil.Arith.TDich5_A1
import StacksFrontier.AlgebraicGeometry.GroupScheme.Differentials
import StacksFrontier.AlgebraicGeometry.AmpleCurve.Basic
import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Invertible
import StacksFrontier.AlgebraicGeometry.FunctionField.ProductFunctionField

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj Opposite
open scoped CategoryTheory.MonObj

/-!
# Leaf A10 (ThetaAlbanese), round 10: G2a, hence A10 from the A1 theta data alone

Convention of `TAlbR6_A10`: `D(a, b) = ι b · u(a)⁻¹` on `X × X`, family over the second factor.

Proved (standard axioms):
* `grpObjOfDiff`: if `i : C ↪ B` is a monomorphism into a commutative group object, `p` a point of
  `C`, and the difference map `diffMap i (p ≫ i)` factors through `i`, then `C` is a group object
  (via `GrpObj.ofRepresentableBy`: `Y ↦ u(Hom(Y, C))` is a subgroup of `Hom(Y, B)`).
* `false_of_grpObj_of_genus_two`: a smooth proper geometrically irreducible curve of genus `2`
  with `H⁰(𝒪) = k` carries no group-object structure (`Ω` free by Stacks 047I, so `deg Ω = 0`;
  but `deg Ω = 2g − 2 = 2` by Stacks 0C1A).
* `zeroScheme_zero`: the zero scheme of the zero section is `⊥`.
* **`exists_open_fibreSection_ne_zero` (G2a)**: from the A1 data `L₀, hL, s₀, j, hj` alone.
* **`differenceMapDivisor_of_theta`**: `DifferenceMapDivisor` from `hB`, `L₀, hL, s₀, hs₀, j, hj`
  (combining G1′ `TAlbR9G1.invCurveDegreeTwo`, G2a and
  `TAlbR9.differenceMapDivisor_of_invDegree_of_genericNonvanishing`).
-/

universe u

noncomputable section

namespace RamanujanWeil.Arith.TAlbR10

open RamanujanWeil.Arith.TAlbR2 RamanujanWeil.Arith.TAlbR6

section GroupOfDifference

variable {S₀ : Scheme.{u}} {C B : Over S₀} [GrpObj B] [IsCommMonObj B]
  (i : C ⟶ B) [Mono i] (x : 𝟙_ (Over S₀) ⟶ B) (p : 𝟙_ (Over S₀) ⟶ C) (hp : p ≫ i = x)
  (δ : C ⊗ C ⟶ C) (hδ : δ ≫ i = diffMap i x)

theorem comp_pointedMap_eq {Y : Over S₀} (a : Y ⟶ C) :
    a ≫ pointedMap i x = a ≫ i * (toUnit Y ≫ x)⁻¹ := by
  rw [pointedMap, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc,
    toUnit_unique (a ≫ toUnit C) (toUnit Y)]

include i in
theorem pointedMap_injective {Y : Over S₀} (a b : Y ⟶ C)
    (h : a ≫ pointedMap i x = b ≫ pointedMap i x) : a = b := by
  rw [comp_pointedMap_eq, comp_pointedMap_eq] at h
  exact (cancel_mono i).1 (mul_right_cancel h)

include hδ in
theorem lift_comp_delta_comp_pointedMap {Y : Over S₀} (a b : Y ⟶ C) :
    (lift a b ≫ δ) ≫ pointedMap i x = b ≫ pointedMap i x * (a ≫ pointedMap i x)⁻¹ := by
  rw [comp_pointedMap_eq, Category.assoc, hδ, diffMap, MonObj.comp_mul, GrpObj.comp_inv,
    lift_snd_assoc, lift_fst_assoc, comp_pointedMap_eq, comp_pointedMap_eq]
  exact mul_right_comm _ _ _

include hp in
theorem toUnit_comp_comp_pointedMap {Y : Over S₀} :
    (toUnit Y ≫ p) ≫ pointedMap i x = 1 :=
  comp_pointedMap i x _ (by rw [Category.assoc, hp])

/-- The image of `Hom(Y, C)` under `u = i · x⁻¹` is a subgroup of `Hom(Y, B)`. -/
def imageSubgroup (Y : Over S₀) : Subgroup (Y ⟶ B) :=
  Subgroup.ofDiv (Set.range fun a : Y ⟶ C => a ≫ pointedMap i x)
    ⟨_, toUnit Y ≫ p, rfl⟩ (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact ⟨lift b a ≫ δ, lift_comp_delta_comp_pointedMap i x δ hδ b a⟩)

theorem mem_imageSubgroup {Y : Over S₀} (φ : Y ⟶ B) :
    φ ∈ imageSubgroup i x p δ hδ Y ↔ ∃ a : Y ⟶ C, a ≫ pointedMap i x = φ := Iff.rfl

/-- The presheaf of groups `Y ↦ u(Hom(Y, C))`. -/
def imageFunctor : (Over S₀)ᵒᵖ ⥤ GrpCat.{u} where
  obj Y := GrpCat.of (imageSubgroup i x p δ hδ Y.unop)
  map {Y Y'} f := GrpCat.ofHom
    { toFun := fun h => ⟨f.unop ≫ h.1, by
        obtain ⟨a, ha⟩ := (mem_imageSubgroup i x p δ hδ h.1).1 h.2
        exact ⟨f.unop ≫ a, by
          show (f.unop ≫ a) ≫ pointedMap i x = f.unop ≫ h.1
          rw [Category.assoc, ha]⟩⟩
      map_one' := by
        apply Subtype.ext
        change f.unop ≫ (1 : Y.unop ⟶ B) = 1
        exact MonObj.comp_one _
      map_mul' := fun a b => by
        apply Subtype.ext
        change f.unop ≫ (a.1 * b.1) = f.unop ≫ a.1 * f.unop ≫ b.1
        exact MonObj.comp_mul _ _ _ }
  map_id Y := by
    refine GrpCat.ext fun h => Subtype.ext ?_
    change 𝟙 _ ≫ h.1 = h.1
    exact Category.id_comp _
  map_comp f g := by
    refine GrpCat.ext fun h => Subtype.ext ?_
    change (g.unop ≫ f.unop) ≫ h.1 = g.unop ≫ f.unop ≫ h.1
    exact Category.assoc _ _ _

/-- `C` represents the presheaf of groups `Y ↦ u(Hom(Y, C))`. -/
def imageRepresentableBy :
    (imageFunctor i x p δ hδ ⋙ forget _).RepresentableBy C where
  homEquiv {Y} := Equiv.ofBijective
    (fun a : Y ⟶ C => (⟨a ≫ pointedMap i x, a, rfl⟩ : imageSubgroup i x p δ hδ Y))
    ⟨fun a b h => pointedMap_injective i x a b (congrArg Subtype.val h),
      fun h => by
        obtain ⟨a, ha⟩ := (mem_imageSubgroup i x p δ hδ h.1).1 h.2
        exact ⟨a, Subtype.ext ha⟩⟩
  homEquiv_comp f g := by
    apply Subtype.ext
    change (f ≫ g) ≫ pointedMap i x = f ≫ g ≫ pointedMap i x
    exact Category.assoc _ _ _

/-- **A curve closed under the difference map is a group object.** If `i : C ↪ B` is a
monomorphism into a commutative group object, `p` is a point of `C` with `i p = x`, and the
difference map `D(a, b) = i b · (i a)⁻¹ · x` factors through `i`, then `C` is a group object. -/
def grpObjOfDiff : GrpObj C :=
  GrpObj.ofRepresentableBy C (imageFunctor i x p δ hδ) (imageRepresentableBy i x p δ hδ)

end GroupOfDifference

section NoGroupCurve

/-- **A smooth proper curve of genus `2` is not a group scheme.** For a group object over a
field, `Ω` is free (Stacks 047I), hence `Ω ≅ 𝒪` on a curve and `deg Ω = 0`, but
`deg Ω = 2g − 2 = 2` (Stacks 0C1A). -/
theorem false_of_grpObj_of_genus_two (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsCurve k p] [Smooth p] [IsProper p] [GeometricallyIrreducible p]
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop)] (hg : genus p = 2)
    [GrpObj (Over.mk p)] (x : X) : False := by
  obtain ⟨I, ⟨e⟩⟩ := GroupSchemeDifferentials.exists_free_iso_relativeDifferentials_of_field k X p
  haveI : SmoothOfRelativeDimension 1 p :=
    Stacks.Curves.smoothOfRelativeDimension_one_of_topologicalKrullDim_eq_one k p
      (by exact_mod_cast (IsCurve.topologicalKrullDim_eq_one (k := k) (f := p)))
  obtain ⟨eI⟩ := RamanujanWeil.Arith.TDich5.nonempty_equiv_fin_of_iso_free p 1 one_ne_zero x e
  haveI : Unique I := eI.unique
  haveI := RamanujanWeil.Arith.TAlbR4.DiffDeg.isInvertible_relativeDifferentials_of_isCurve p
  have h1 :=
    RamanujanWeil.Arith.TAlbR4.DiffDeg.invertibleCurveDegree_relativeDifferentials_eq_two_mul_genus_sub_two p
  rw [invertibleCurveDegree_eq_of_iso k p _
    (e ≪≫ Stacks.SheafOfModules.Invertible.freeUniqueIso I),
    invertibleCurveDegree_unit_eq_zero, hg] at h1
  norm_num at h1

end NoGroupCurve

section ZeroScheme

/-- The zero scheme of the zero section is the whole scheme. -/
theorem zeroScheme_zero (X : Scheme.{u}) (M : X.Modules) :
    Stacks.RegularSectionSequence.zeroScheme X M 0 = ⊥ := by
  refine le_bot_iff.1 ?_
  intro U
  show (Stacks.RegularSectionSequence.zeroScheme X M 0).ideal U ≤
    (⊥ : X.IdealSheafData).ideal U
  refine (Scheme.IdealSheafData.ideal_ofIdeals_le _ U).trans ?_
  rw [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, Ideal.span_le]
  rintro a ⟨φ, rfl⟩
  rw [map_zero, map_zero]
  exact (⊥ : Ideal Γ(X, U.1)).zero_mem

end ZeroScheme

section Final

set_option maxHeartbeats 4000000

open RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ RamanujanWeil.Arith.TAlbR7 Stacks.PicardFunctor

variable {K : Type u} [Field K] [Fintype K]
  {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B] [IsCommMonObj B]
  [AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) B]
  (T : ThetaCurveGeom B)
  (S : BigFppfSite.{u}) (hX : S.Contains T.X)
  (hk : S.Contains (Spec (.of (AlgebraicClosure K)))) (f : S.obj hX ⟶ S.obj hk)
  (hf : S.inclusion.map f = T.incl ≫ B.hom)

/-- **G2a (generic nonvanishing).** With the A1 theta data (`ι : X ≅ Z(s₀) ↪ B`), there is a
nonempty open `U ⊆ X` such that for every rational point `b ∈ U` the restriction `D_b^* s₀` of
`D^* s₀` to the fibre `X × {b}` is nonzero.

Proof. Let `Z = Z(D^* s₀) = D^{-1} Z(s₀)` on the integral scheme `X ×_K̄ X`. If `Z` has full
support, then `Z = ⊥`, so `D` factors through `Z(s₀) ≅ X` as `δ`, which makes `X` a group object
(`grpObjOfDiff`); impossible for a curve of genus `2` (`false_of_grpObj_of_genus_two`). Otherwise
`U = pr₂(X × X ∖ Z)` is open (`pr₂` is universally open, a base change of `X → Spec K̄`) and
nonempty, and for `b = pr₂ w ∈ U` with `w ∉ Z`, `w` lies on the fibre `X × {b}`, so
`D_b^* s₀ = 0` would force `w ∈ Z`. -/
theorem exists_open_fibreSection_ne_zero
    (L₀ : B.left.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)
    (s₀ : Γ(L₀, ⊤))
    (j : T.X ≅ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subscheme)
    (hj : T.incl = j.hom ≫ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subschemeι) :
    ∃ U : Set ((Over.post (X := S.obj hk) S.inclusion).obj (curveObj S hX hk f)).left,
      IsOpen U ∧ U.Nonempty ∧ ∀ g : baseObj S hk ⟶ curveObj S hX hk f,
        ((Over.post (X := S.obj hk) S.inclusion).map g).left
            (IsLocalRing.closedPoint (AlgebraicClosure K)) ∈ U →
          TAlbR9.fibreSection T S hX hk f hf L₀ s₀ g ≠ 0 := by
  letI := isCurve_f T S hX hk f hf
  letI := geomIrred_f T S hX hk f hf
  letI := smooth_f T S hX hk f hf
  letI := proper_f T S hX hk f hf
  letI := projVar_f T S hX hk f hf
  haveI hLi : SheafOfModules.IsInvertible B.left.sheaf.obj B.left.ringCatSheaf.property L₀ := hL
  haveI : AlgebraicGeometry.IsIntegral T.X := T.isCurve.toIsVariety.toIsIntegral
  set Dm := (differenceMap T S hX hk f hf).left with hDm
  set Zf := Stacks.RegularSectionSequence.zeroScheme _ ((Scheme.Modules.pullback Dm).obj L₀)
    (pullbackGlobalSections Dm L₀ s₀) with hZfdef
  have hZf : Zf = (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).comap Dm :=
    Stacks.Divisors.zeroScheme_pullback Dm L₀ s₀
  by_cases hsupp : Zf.support = ⊤
  · exfalso
    haveI : AlgebraicGeometry.IsIntegral (curveOver S hX hk f ⊗ curveOver S hX hk f).left :=
      IsIntegral.pullback_of_isAlgClosed (AlgebraicClosure K) (S.inclusion.map f)
        (S.inclusion.map f)
    have hbot : Zf = ⊥ := Scheme.IdealSheafData.support_eq_top_iff.1 hsupp
    rw [hZf] at hbot
    have hker : (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subschemeι.ker ≤
        Dm.ker := by
      rw [Scheme.IdealSheafData.ker_subschemeι, ← Scheme.IdealSheafData.map_bot,
        Scheme.IdealSheafData.le_map_iff_comap_le, hbot]
    set l := IsClosedImmersion.lift _ Dm hker with hldef
    have hl : l ≫ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subschemeι = Dm :=
      IsClosedImmersion.lift_fac _ _ _
    have hlj : (l ≫ j.inv) ≫ T.incl = Dm := by
      rw [hj, Category.assoc, Iso.inv_hom_id_assoc, hl]
    let δ : curveOver S hX hk f ⊗ curveOver S hX hk f ⟶ curveOver S hX hk f :=
      Over.homMk (l ≫ j.inv) (by
        change (l ≫ j.inv) ≫ S.inclusion.map f = _
        rw [hf, ← Category.assoc, hlj]
        exact Over.w (differenceMap T S hX hk f hf))
    have hδ : δ ≫ inclOver T S hX hk f hf = diffMap (inclOver T S hX hk f hf) (basePt T) := by
      apply Over.OverMorphism.ext
      exact hlj
    haveI : IsClosedImmersion T.incl := hj ▸ inferInstance
    haveI : Mono (inclOver T S hX hk f hf).left := inferInstanceAs (Mono T.incl)
    haveI : Mono (inclOver T S hX hk f hf) := Over.mono_of_mono_left _
    letI : GrpObj (curveOver S hX hk f) :=
      grpObjOfDiff (inclOver T S hX hk f hf) (basePt T) (basePoint T S hX hk f hf) δ hδ
    haveI : IsIso ((Scheme.ΓSpecIso (.of (AlgebraicClosure K))).inv ≫
        (S.inclusion.map f).appTop) :=
      RamanujanWeil.C7.isIso_ΓSpecIso_inv_appTop (AlgebraicClosure K) (S.inclusion.map f)
    exact false_of_grpObj_of_genus_two (AlgebraicClosure K) (S.inclusion.map f)
      (by rw [hf]; exact T.genus_eq) (T.σ (IsLocalRing.closedPoint (AlgebraicClosure K)))
  · obtain ⟨w, hw⟩ : ∃ w : (curveOver S hX hk f ⊗ curveOver S hX hk f).left,
        w ∉ (Zf.support : Set _) := by
      by_contra h
      push_neg at h
      exact hsupp (TopologicalSpace.Closeds.ext (Set.eq_univ_of_forall h))
    let pr2 := pullback.snd (S.inclusion.map f) (S.inclusion.map f)
    haveI : AlgebraicGeometry.IsIntegral (S.inclusion.obj (S.obj hk)) :=
      inferInstanceAs (AlgebraicGeometry.IsIntegral (Spec (.of (AlgebraicClosure K))))
    haveI : Subsingleton (S.inclusion.obj (S.obj hk)) :=
      inferInstanceAs (Subsingleton (Spec (.of (AlgebraicClosure K))))
    haveI hUO : UniversallyOpen (S.inclusion.map f) := inferInstance
    haveI : UniversallyOpen pr2 := UniversallyOpen.snd (S.inclusion.map f) (S.inclusion.map f)
    let W : Set (curveOver S hX hk f ⊗ curveOver S hX hk f).left := (Zf.support : Set _)ᶜ
    have hwW : w ∈ W := hw
    refine ⟨pr2 '' W, pr2.isOpenMap _ Zf.support.isClosed.isOpen_compl,
      ⟨pr2 w, w, hwW, rfl⟩, ?_⟩
    rintro g ⟨w, hwW, hwg⟩ hzero
    apply hwW
    have sq := baseChangeMap_isPullback_proj S hX hk f g
    obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := baseChangeProj S hX hk f (curveObj S hX hk f))
      (g := S.inclusion.map g.left) w (IsLocalRing.closedPoint (AlgebraicClosure K)) hwg
    set φ := baseChangeMap S hX hk f g with hφ
    have hφz : φ (sq.isoPullback.inv z) = w := by
      rw [← Scheme.Hom.comp_apply, sq.isoPullback_inv_fst, hz1]
    haveI : SheafOfModules.IsInvertible _ _ ((Scheme.Modules.pullback Dm).obj L₀) :=
      Stacks.ProjectiveBundleQuotients.isInvertible_pullback_obj Dm L₀
    have hc : Zf.comap φ = ⊥ := by
      have e := Stacks.Divisors.zeroScheme_pullback φ ((Scheme.Modules.pullback Dm).obj L₀)
        (pullbackGlobalSections Dm L₀ s₀)
      refine Eq.trans e.symm ?_
      change Stacks.RegularSectionSequence.zeroScheme _ _
        (TAlbR9.fibreSection T S hX hk f hf L₀ s₀ g) = ⊥
      rw [hzero]
      exact zeroScheme_zero _ _
    have hmem : sq.isoPullback.inv z ∈ ((Zf.comap φ).support : Set _) := by
      rw [hc, Scheme.IdealSheafData.support_bot]
      trivial
    rw [Scheme.IdealSheafData.support_comap] at hmem
    rw [← hφz]
    exact hmem

/-- **Leaf A10 (`DifferenceMapDivisor`) from the A1 theta data alone.** For a theta curve
`ι : X ↪ B` of genus `2` in an abelian surface `B` over `K̄`, cut out as the zero scheme of a
nonzero section `s₀` of an invertible `L₀` (`ι = X ≅ Z(s₀) ↪ B`),
`Q(D) = [Δ] + [{σ} × X] + pr^* N` on `X ×_K̄ X`. -/
theorem differenceMapDivisor_of_theta (hB : Stacks.Groupoids.abelianVarietyDimension B = 2)
    (L₀ : B.left.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)
    (s₀ : Γ(L₀, ⊤)) (hs₀ : s₀ ≠ 0)
    (j : T.X ≅ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subscheme)
    (hj : T.incl = j.hom ≫ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subschemeι) :
    letI := isCurve_f T S hX hk f hf
    letI := geomIrred_f T S hX hk f hf
    letI := smooth_f T S hX hk f hf
    letI := proper_f T S hX hk f hf
    letI := projVar_f T S hX hk f hf
    DifferenceMapDivisor T S hX hk f hf L₀ hL := by
  letI := isCurve_f T S hX hk f hf
  letI := geomIrred_f T S hX hk f hf
  letI := smooth_f T S hX hk f hf
  letI := proper_f T S hX hk f hf
  letI := projVar_f T S hX hk f hf
  have h1 := TAlbR9G1.invCurveDegreeTwo T S hX hk f hf hB L₀ hL s₀ hs₀ j hj
  have h2 := exists_open_fibreSection_ne_zero T S hX hk f hf L₀ hL s₀ j hj
  exact TAlbR9.differenceMapDivisor_of_invDegree_of_genericNonvanishing T S hX hk f hf L₀ hL s₀
    j hj h1 h2

end Final

end RamanujanWeil.Arith.TAlbR10

