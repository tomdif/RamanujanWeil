import RamanujanWeil.Arith.TDichR8_H5
import RamanujanWeil.Arith.TDichR5_N3
import RamanujanWeil.Arith.TDichR4_H3
import RamanujanWeil.Arith.TDichR3_H4
import StacksFrontier.AlgebraicGeometry.Curves.FunctionFieldCategories
import StacksFrontier.AlgebraicGeometry.Curves.ModelNormalization
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed

/-!
# Leaf H6 (dichotomy) — an integral `Θ` has normalization of genus `≥ 2`

Let `B` be an abelian surface over `k = k̄`, `M` invertible and `0 ≠ t ∈ Γ(B, M)` with integral
zero scheme `Θ = Z(t)`, and `ν : Θ^ν → Θ` its normalization (a smooth projective curve).

* **Genus 0.** If `B` admits no nonconstant maps from smooth proper genus-0 curves (leaf H3 for
  the level quotient), `Θ^ν → B` is constant; `ν` is surjective, so `Θ` is a point, against
  `dim Θ = 1`.
* **Genus 1.** By leaf H4, `Θ^ν ≅ C` (an elliptic curve) with `Θ^ν → B` equal to
  `φ(·)·b` for a homomorphism `φ : C → B`. Take a rational point `y ∉ Θ` and `x = y b⁻¹`. If
  `t_x(Θ) ∩ Θ ≠ ∅` it has a closed (= rational) point `p` and `p = φ(c₁) b`,
  `x p = φ(c₂) b`, so `y = φ(c₂ c₁⁻¹) b ∈ Θ`: contradiction. So `Θ ∩ t_x^{-1} Θ = ∅`, and by
  N2 + Tag 0BEU (as in N3), `M · M = M · t_x^*M = dim Γ(Θ ∩ t_x^{-1}Θ, 𝒪) = 0`.

Hence if `M · M ≠ 0` (on the level quotient `L · L = 2`, leaf P3), `genus Θ^ν ≥ 2`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.TDichR9

open RamanujanWeil.Arith.TDichR3N2 RamanujanWeil.Arith.TDichR5N3 Stacks.Groupoids
  RamanujanWeil.Arith.Deuring.Geom RamanujanWeil.Arith.Deuring.Geom.G7

attribute [local instance] isInvertible_pullback' isInvertible_vecTwo

/-! ### The normalization of an integral proper curve over `k = k̄` -/

section Norm

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (g : X ⟶ Spec (.of k))
  [IsProper g] [IsIntegral X]

theorem isVariety_of_isProper : IsVariety k g := { }

theorem isCurve_norm (hX : topologicalKrullDim X = 1) :
    IsCurve k (normalizationOverField k g ≫ g) := by
  have := isVariety_of_isProper g
  have := isVariety_normalizationOverField k g
  exact (isCurve_iff k _).2 ⟨this, by rw [topologicalKrullDim_normalizationSchemeOverField k g, hX]⟩

theorem smooth_norm (hX : topologicalKrullDim X = 1) :
    Smooth (normalizationOverField k g ≫ g) := by
  have hfin := finite_irreducibleComponents_of_locallyOfFiniteType k g
  have : IsNormal (normalizationSchemeOverField k g) := Scheme.isNormal_normalizationScheme X hfin
  have := isCurve_norm g hX
  have : IsFinite (normalizationOverField k g) := isFinite_normalizationOverField k g
  have : IsLocallyNoetherian (normalizationSchemeOverField k g) :=
    LocallyOfFiniteType.isLocallyNoetherian (normalizationOverField k g ≫ g)
  have hreg := isRegular_of_isNormal_of_topologicalKrullDim_le_one
    (normalizationSchemeOverField k g)
    (IsCurve.topologicalKrullDim_eq_one (normalizationOverField k g ≫ g)).le
  exact smooth_of_isRegular_of_perfectField k _ hreg

theorem isProper_norm : IsProper (normalizationOverField k g ≫ g) :=
  isProper_normalizationOverField_comp k g

theorem geometricallyIrreducible_norm (hX : topologicalKrullDim X = 1) :
    GeometricallyIrreducible (normalizationOverField k g ≫ g) := by
  have := isCurve_norm g hX
  exact geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k _ _

theorem isProjectiveVariety_norm (hX : topologicalKrullDim X = 1) :
    IsProjectiveVariety k (normalizationOverField k g ≫ g) := by
  have := isCurve_norm g hX
  have := isProper_norm g
  exact (isProjectiveVariety_iff k _).2 ⟨inferInstance, isProjectiveMorphism_of_isProper_of_isCurve k _⟩

theorem surjective_norm : Function.Surjective (normalizationOverField k g) := by
  have := isFinite_normalizationOverField k g
  have := isDominant_normalizationOverField k g
  exact (surjective_of_isDominant_of_isClosed_range _
    (normalizationOverField k g).isClosedMap.isClosed_range).surj

end Norm

/-! ### Translations `z ↦ z · b` -/

section Transl

variable {k : Type u} [Field k] (B : Over (Spec (.of k))) [GrpObj B]

theorem comp_translR {Y : Over (Spec (.of k))} (f : Y ⟶ B) (b : Pt B) :
    f ≫ ThetaJ.transl b = f * (SemiCartesianMonoidalCategory.toUnit Y ≫ b) := by
  rw [ThetaJ.transl, MonObj.comp_mul, Category.comp_id, ← Category.assoc,
    SemiCartesianMonoidalCategory.toUnit_unique (f ≫ SemiCartesianMonoidalCategory.toUnit B)
      (SemiCartesianMonoidalCategory.toUnit Y)]

theorem pt_comp_translR (p b : Pt B) : p ≫ ThetaJ.transl b = p * b := by
  rw [comp_translR, SemiCartesianMonoidalCategory.toUnit_unique
    (SemiCartesianMonoidalCategory.toUnit _) (𝟙 _), Category.id_comp]

theorem transl_inv_comp_transl (b : Pt B) : ThetaJ.transl b⁻¹ ≫ ThetaJ.transl b = 𝟙 B := by
  rw [comp_translR, ThetaJ.transl, mul_assoc, ← MonObj.comp_mul, inv_mul_cancel,
    MonObj.comp_one, mul_one]

end Transl

/-! ### Genus one: a translate disjoint from `Θ` -/

section GenusOne

variable {k : Type u} [Field k] [IsAlgClosed k] (B : Over (Spec (.of k))) [GrpObj B]
  [AlgebraicGeometry.IsAbelianVariety k B]

/-- **Genus-one case.** Let `Θ ⊆ B` be a closed subscheme, not all of `B`, which is the image of
a smooth projective genus-one curve `X → B`. Then some translate `t_x(Θ)` is disjoint from `Θ`. -/
theorem exists_disjoint_transl_of_genus_one (Θ : B.left.IdealSheafData)
    (hy : ∃ y : B.left, y ∉ (Θ.support : Set B.left))
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    [IsCurve k sX] [GeometricallyIrreducible sX] [Smooth sX] [IsProper sX]
    [IsProjectiveVariety k sX] (hg : genus sX = 1)
    (incl : X ⟶ B.left) (hι : incl ≫ B.hom = sX)
    (hrange : Set.range incl = (Θ.support : Set B.left)) :
    ∃ x : Pt B, ∀ z ∈ (Θ.support : Set B.left),
      (LevelDescent.transl x).left z ∉ (Θ.support : Set B.left) := by
  classical
  -- a rational point `y ∉ Θ`
  obtain ⟨y0, hy0⟩ := hy
  haveI : IrreducibleSpace B.left := GeometricallyIrreducible.irreducibleSpace_of_subsingleton B.hom
  haveI : Nonempty B.left := ⟨y0⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, hpy⟩ :=
    (dense_setOf_rationalPoint_notMem k B.hom Θ.support.isClosed ⟨y0, hy0⟩).nonempty
  let yP : Pt B := Over.homMk p (by rw [hp]; rfl)
  -- a rational point of `X` and the elliptic structure (leaf H4)
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : Nonempty X := IsIntegral.nonempty
  obtain ⟨σ, hσ⟩ := Stacks.PicardFunctor.exists_section_of_isAlgClosed k sX
  obtain ⟨C, _, _, e, he, -, -, φ, hφm, hφ⟩ := H4.elliptic_of_genus_one B sX hg σ hσ incl hι
  set b := H4.imPt sX σ hσ incl hι with hb
  have hinv := congrArg CommaMorphism.left (transl_inv_comp_transl B b)
  simp only [Over.comp_left, Over.id_left] at hinv
  have hm : ∀ c : Pt C, ((c ≫ φ) * b).left = c.left ≫ e.hom ≫ incl := by
    intro c
    rw [← pt_comp_translR, Over.comp_left, Over.comp_left, hφ]
    simp only [Category.assoc, hinv, Category.comp_id]
  have key1 : ∀ c : Pt C,
      ((c ≫ φ) * b).left (IsLocalRing.closedPoint k) ∈ (Θ.support : Set B.left) := by
    intro c
    rw [← hrange, hm]
    exact ⟨(c.left ≫ e.hom).base (IsLocalRing.closedPoint k), rfl⟩
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace sX
  have key2 : ∀ q : Pt B, q.left (IsLocalRing.closedPoint k) ∈ (Θ.support : Set B.left) →
      ∃ c : Pt C, (c ≫ φ) * b = q := by
    intro q hq
    rw [← hrange] at hq
    obtain ⟨w0, hw0⟩ := hq
    have hcl : IsClosed (incl ⁻¹' {q.left (IsLocalRing.closedPoint k)}) :=
      (H3.isClosed_ptImg q).preimage incl.continuous
    obtain ⟨w, hw, hwc0⟩ := nonempty_inter_closedPoints ⟨w0, hw0⟩ hcl.isLocallyClosed
    have hwc : IsClosed ({w} : Set X) := hwc0
    let c : Pt C := Over.homMk (pointOfClosedPoint sX w hwc ≫ e.inv) (by
      rw [← he, Category.assoc, Iso.inv_hom_id_assoc]; exact pointOfClosedPoint_comp sX w hwc)
    refine ⟨c, H3.pt_ext ?_⟩
    show ((c ≫ φ) * b).left (IsLocalRing.closedPoint k) = q.left (IsLocalRing.closedPoint k)
    rw [hm]
    have hc : c.left ≫ e.hom = pointOfClosedPoint sX w hwc := by
      show (pointOfClosedPoint sX w hwc ≫ e.inv) ≫ e.hom = _
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, hc]
    show incl.base ((pointOfClosedPoint sX w hwc).base (IsLocalRing.closedPoint k)) = _
    exact (congrArg incl.base (pointOfClosedPoint_apply sX w hwc _)).trans hw
  -- the translation
  refine ⟨yP * b⁻¹, fun z hz hTz => ?_⟩
  haveI : JacobsonSpace B.left := LocallyOfFiniteType.jacobsonSpace B.hom
  have hS : IsClosed ((Θ.support : Set B.left) ∩
      (LevelDescent.transl (yP * b⁻¹)).left ⁻¹' (Θ.support : Set B.left)) :=
    Θ.support.isClosed.inter (Θ.support.isClosed.preimage (LevelDescent.transl _).left.continuous)
  have hne : ((Θ.support : Set B.left) ∩
      (LevelDescent.transl (yP * b⁻¹)).left ⁻¹' (Θ.support : Set B.left)).Nonempty :=
    ⟨z, hz, hTz⟩
  obtain ⟨z0, ⟨hz0, hTz0⟩, hz0c0⟩ := nonempty_inter_closedPoints hne hS.isLocallyClosed
  have hz0c : IsClosed ({z0} : Set B.left) := hz0c0
  let pz : Pt B := Over.homMk (pointOfClosedPoint B.hom z0 hz0c) (by
    exact pointOfClosedPoint_comp B.hom z0 hz0c)
  have hpz : pz.left (IsLocalRing.closedPoint k) = z0 := pointOfClosedPoint_apply _ _ _ _
  obtain ⟨c1, hc1⟩ := key2 pz (by rw [hpz]; exact hz0)
  obtain ⟨c2, hc2⟩ := key2 (pz ≫ LevelDescent.transl (yP * b⁻¹)) (by
    show (LevelDescent.transl (yP * b⁻¹)).left.base (pz.left.base (IsLocalRing.closedPoint k)) ∈ _
    rw [hpz]; exact hTz0)
  rw [TDichR5N3.pt_comp_transl] at hc2
  have e1 : c1 ≫ φ = pz * b⁻¹ := by rw [← hc1]; group
  have e2 : c2 ≫ φ = (yP * b⁻¹) * pz * b⁻¹ := by rw [← hc2]; group
  have hyy : ((c2 * c1⁻¹) ≫ φ) * b = yP := by
    rw [MonObj.mul_comp, GrpObj.inv_comp, e1, e2]; group
  apply hpy
  have := key1 (c2 * c1⁻¹)
  rw [hyy] at this
  exact this

end GenusOne

/-! ### A translate disjoint from `Θ` forces `M · M = 0` -/

section Disjoint

variable {k : Type u} [Field k] [IsAlgClosed k] (B : Over (Spec (.of k))) [GrpObj B]
  [AlgebraicGeometry.IsAbelianVariety k B]

theorem not_factor_of_disjoint₀ {X : Scheme.{u}} (C : X.IdealSheafData)
    [Nonempty C.subscheme] (T : X ⟶ X)
    (hx : ∀ z ∈ (C.support : Set X), T z ∉ (C.support : Set X)) :
    ¬ ∃ g : C.subscheme ⟶ C.subscheme, g ≫ C.subschemeι = (C.subschemeι ≫ 𝟙 X) ≫ T := by
  rintro ⟨g, hg⟩
  obtain ⟨w0⟩ := (inferInstance : Nonempty C.subscheme)
  have h1 : C.subschemeι w0 ∈ (C.support : Set X) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨w0, rfl⟩
  apply hx _ h1
  rw [← Scheme.IdealSheafData.range_subschemeι]
  refine ⟨g w0, ?_⟩
  rw [← Scheme.Hom.comp_apply, hg]
  rfl

theorem not_factor_of_disjoint {X : Scheme.{u}} {C E : X.IdealSheafData} (hE : E = C)
    [Nonempty C.subscheme] (T : X ⟶ X)
    (hx : ∀ z ∈ (C.support : Set X), T z ∉ (C.support : Set X)) :
    ¬ ∃ g : E.subscheme ⟶ C.subscheme, g ≫ C.subschemeι = (E.subschemeι ≫ 𝟙 X) ≫ T := by
  subst hE
  exact not_factor_of_disjoint₀ _ T hx

theorem isEmpty_comap_of_disjoint {X : Scheme.{u}} (C : X.IdealSheafData)
    (T : X ⟶ X) (hx : ∀ z ∈ (C.support : Set X), T z ∉ (C.support : Set X)) :
    IsEmpty ((C.comap T).comap (C.subschemeι ≫ 𝟙 X)).subscheme := by
  refine ⟨fun y => ?_⟩
  have h1 : ((C.comap T).comap (C.subschemeι ≫ 𝟙 X)).subschemeι y ∈
      (((C.comap T).comap (C.subschemeι ≫ 𝟙 X)).support : Set _) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨y, rfl⟩
  simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
    Set.mem_preimage] at h1
  set w := ((C.comap T).comap (C.subschemeι ≫ 𝟙 X)).subschemeι y
  have h2 : (C.subschemeι ≫ 𝟙 X) w ∈ (C.support : Set X) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨w, by rw [Category.comp_id]⟩
  exact hx _ h2 h1

theorem subFinrank_eq_zero_of_isEmpty {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (h : Y ⟶ X)
    (J : Y.IdealSheafData) [IsEmpty J.subscheme] : subFinrank k f h J = 0 := by
  letI : Algebra k Γ(J.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ ((J.subschemeι ≫ h) ≫ f).appTop).hom.toAlgebra
  show Module.finrank k Γ(J.subscheme, ⊤) = 0
  exact Module.finrank_zero_of_subsingleton

theorem isEmpty_comap_of_disjoint' {X : Scheme.{u}} {C E J : X.IdealSheafData} (hE : E = C)
    (T : X ⟶ X) (hJ : J = C.comap T)
    (hx : ∀ z ∈ (C.support : Set X), T z ∉ (C.support : Set X)) :
    IsEmpty (J.comap (E.subschemeι ≫ 𝟙 X)).subscheme := by
  subst hJ; subst hE; exact isEmpty_comap_of_disjoint _ T hx

theorem subFinrank_eq_zero_of_isEmpty' {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (h : Y ⟶ X)
    (J : Y.IdealSheafData) (hJ : IsEmpty J.subscheme) : subFinrank k f h J = 0 :=
  subFinrank_eq_zero_of_isEmpty f h J

/-- **Disjoint translate ⇒ `M · M = 0`.** On an abelian surface over `k = k̄`, let `M` be invertible
with a section `s` whose zero scheme `Θ` is an integral curve. If some translate `t_x(Θ)` is
disjoint from `Θ`, then `M · M = 0` (`M · M = M · t_x^*M = dim Γ(Θ ∩ t_x^{-1}Θ, 𝒪) = 0`). -/
theorem selfInt_eq_zero_of_disjoint (h2 : abelianVarietyDimension B = 2)
    (hd : topologicalKrullDim B.left ≤ ((2 : ℕ) : WithBot ℕ∞))
    (M : B.left.Modules) [hM : SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 M]
    (s : Γ(M, ⊤)) [IsIntegral (zeroScheme B.left M s).subscheme]
    (hdim : topologicalKrullDim (zeroScheme B.left M s).subscheme = ((1 : ℕ) : WithBot ℕ∞))
    (x : Pt B) (hx : ∀ z ∈ ((zeroScheme B.left M s).support : Set B.left),
      (LevelDescent.transl x).left z ∉ ((zeroScheme B.left M s).support : Set B.left)) :
    intersectionNumber k B.hom (𝟙 B.left) 2 hd ![M, M] = 0 := by
  have hB : topologicalKrullDim B.left = ((2 : ℕ) : WithBot ℕ∞) := by
    rw [topologicalKrullDim_eq_abelianVarietyDimension B, h2]
  haveI : IsIntegral B.left := GeometricallyIntegral.isIntegral_of_subsingleton B.hom
  haveI : Nonempty (zeroScheme B.left M s).subscheme := IsIntegral.nonempty
  rw [← int_transl_right B hd M M x]
  have hs1 : pullbackGlobalSections (𝟙 B.left) M s ≠ 0 := by
    intro h0
    obtain ⟨g, hg⟩ :=
      (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme B.left M s (𝟙 _)).mp h0
    obtain ⟨y, hy⟩ := exists_notMem_support B hB (zeroScheme B.left M s) hdim
    apply hy
    have : y ∈ Set.range (zeroScheme B.left M s).subschemeι :=
      ⟨g y, by rw [← Scheme.Hom.comp_apply, hg]; rfl⟩
    rwa [Scheme.IdealSheafData.range_subschemeι] at this
  let M1 := (Scheme.Modules.pullback (𝟙 B.left)).obj M
  let t := Stacks.Divisors.sectionsOfTop M1 (pullbackGlobalSections (𝟙 B.left) M s)
  have ht : IsRegularSection B.left.sheaf.obj B.left.ringCatSheaf.property t :=
    isRegularSection_of_eval_top_ne_zero M1 t (by rwa [Stacks.Divisors.sectionsOfTop_eval_top])
  have hE : zeroScheme B.left M1 (t.eval (op ⊤)) = zeroScheme B.left M s := by
    rw [Stacks.Divisors.sectionsOfTop_eval_top]
    exact (Stacks.Divisors.zeroScheme_pullback (𝟙 B.left) M s).trans
      (Scheme.IdealSheafData.comap_id _)
  have hdE := dim_of_eq hE 1 hdim
  rw [intersectionNumber_eq_of_isRegularSection k B.hom (𝟙 B.left) 1 hd
    ![M, (Scheme.Modules.pullback (LevelDescent.transl x).left).obj M] t ht hdE]
  let T := (Scheme.Modules.pullback (LevelDescent.transl x).left).obj M
  have hfam : (fun j : Fin 1 => ![M, T] j.succ) = ![T] := by funext j; fin_cases j; rfl
  have hcongr := intersectionNumber_congr_family k B.hom
    ((zeroScheme B.left M1 (t.eval (op ⊤))).subschemeι ≫ 𝟙 B.left) 1 hdE hfam
  haveI : IsIntegral (zeroScheme B.left M1 (t.eval (op ⊤))).subscheme := isIntegral_of_eq hE
  have hne : pullbackGlobalSections
      ((zeroScheme B.left M1 (t.eval (op ⊤))).subschemeι ≫ 𝟙 B.left) T
      (pullbackGlobalSections (LevelDescent.transl x).left M s) ≠ 0 := by
    intro h0
    rw [← Stacks.Divisors.pullbackGlobalSections_comp_eq_zero_iff] at h0
    exact not_factor_of_disjoint hE _ hx
      ((pullbackSection_eq_zero_iff_factorsThrough_zeroScheme B.left M s _).mp h0)
  have hcurve := intersectionNumber_curve_eq_finrank k B.hom
    ((zeroScheme B.left M1 (t.eval (op ⊤))).subschemeι ≫ 𝟙 B.left) hdE T
    (pullbackGlobalSections (LevelDescent.transl x).left M s) hne
  refine (hcongr.trans hcurve).trans ?_
  have hJ := isEmpty_comap_of_disjoint' hE (LevelDescent.transl x).left
    (Stacks.Divisors.zeroScheme_pullback (LevelDescent.transl x).left M s) hx
  exact congrArg (fun n : ℕ => (n : ℤ)) (subFinrank_eq_zero_of_isEmpty' _ _ _ hJ)

end Disjoint

/-- `selfInt_eq_zero_of_disjoint` with `Θ` given through an equation (spelling bridge). -/
theorem selfInt_eq_zero_of_disjoint' {k : Type u} [Field k] [IsAlgClosed k]
    (B : Over (Spec (.of k))) [GrpObj B] [AlgebraicGeometry.IsAbelianVariety k B]
    (h2 : abelianVarietyDimension B = 2)
    (hd : topologicalKrullDim B.left ≤ ((2 : ℕ) : WithBot ℕ∞))
    (M : B.left.Modules) [hM : SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 M]
    (s : Γ(M, ⊤)) (Θ : B.left.IdealSheafData) (hC : zeroScheme B.left M s = Θ)
    [IsIntegral Θ.subscheme]
    (hdim : topologicalKrullDim Θ.subscheme = ((1 : ℕ) : WithBot ℕ∞))
    (x : Pt B) (hx : ∀ z ∈ (Θ.support : Set B.left),
      (LevelDescent.transl x).left z ∉ (Θ.support : Set B.left)) :
    intersectionNumber k B.hom (𝟙 B.left) 2 hd ![M, M] = 0 := by
  subst hC
  exact selfInt_eq_zero_of_disjoint B h2 hd M s hdim x hx

/-! ### Leaf H6, generic form -/

section Main

variable {k : Type u} [Field k] [IsAlgClosed k] (B : Over (Spec (.of k))) [GrpObj B]
  [AlgebraicGeometry.IsAbelianVariety k B]

/-- **Leaf H6 (generic form).** Let `B` be an abelian surface over `k = k̄` on which every
morphism from a smooth proper genus-0 curve is constant (leaf H3 on the level quotient), `M`
invertible with `M · M ≠ 0`, and `0 ≠ t ∈ Γ(B, M)` with integral zero scheme `Θ = Z(t)`. Then the
normalization of `Θ` does not have genus `≤ 1`. -/
theorem not_low_genus (h2 : abelianVarietyDimension B = 2)
    (hd : topologicalKrullDim B.left ≤ ((2 : ℕ) : WithBot ℕ∞))
    (hP1 : ∀ {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsProper sX] [Smooth sX] [IsCurve k sX],
      genus sX = 0 → ∀ φ : X ⟶ B.left, φ ≫ B.hom = sX → ∃ b, ∀ x, φ.base x = b)
    (M : B.left.Modules) [hM : SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 M]
    (t : Γ(M, ⊤)) (ht : t ≠ 0)
    (hint : IsIntegral (Stacks.RegularSectionSequence.zeroScheme B.left M t).subscheme)
    (hMM : intersectionNumber k B.hom (𝟙 B.left) 2 hd ![M, M] ≠ 0) :
    ¬ genus (normalizationOverField k
          ((Stacks.RegularSectionSequence.zeroScheme B.left M t).subschemeι ≫ B.hom) ≫
        (Stacks.RegularSectionSequence.zeroScheme B.left M t).subschemeι ≫ B.hom) ≤ 1 := by
  intro hg
  set Θ := Stacks.RegularSectionSequence.zeroScheme B.left M t with hΘ
  haveI : IsIntegral Θ.subscheme := hint
  haveI : IsIntegral B.left := GeometricallyIntegral.isIntegral_of_subsingleton B.hom
  have hB : topologicalKrullDim B.left = ((2 : ℕ) : WithBot ℕ∞) := by
    rw [topologicalKrullDim_eq_abelianVarietyDimension B, h2]
  haveI : Nonempty Θ.subscheme := IsIntegral.nonempty
  have hdim : topologicalKrullDim Θ.subscheme = ((1 : ℕ) : WithBot ℕ∞) :=
    TDich3.topologicalKrullDim_theta_eq k B.hom M (by rw [hB]) t ht
  have hX1 : topologicalKrullDim Θ.subscheme = 1 := by rw [hdim]; rfl
  set g := Θ.subschemeι ≫ B.hom with hgdef
  haveI := isCurve_norm g hX1
  haveI := smooth_norm g hX1
  haveI := isProper_norm g
  haveI := geometricallyIrreducible_norm g hX1
  haveI := isProjectiveVariety_norm g hX1
  set incl := normalizationOverField k g ≫ Θ.subschemeι with hincl
  have hι : incl ≫ B.hom = normalizationOverField k g ≫ g := Category.assoc _ _ _
  have hrange : Set.range incl = (Θ.support : Set B.left) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨normalizationOverField k g w, rfl⟩
    · rintro ⟨θ, rfl⟩
      obtain ⟨w, hw⟩ := surjective_norm g θ
      exact ⟨w, by rw [← hw]; rfl⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hg with h0 | h1
  · -- genus 0: `Θ^ν → B` is constant, so `Θ` is a point
    obtain ⟨b, hb⟩ := hP1 (normalizationOverField k g ≫ g) h0 incl hι
    haveI : Subsingleton Θ.subscheme := by
      constructor
      intro θ₁ θ₂
      obtain ⟨w₁, rfl⟩ := surjective_norm g θ₁
      obtain ⟨w₂, rfl⟩ := surjective_norm g θ₂
      apply Θ.subschemeι.isClosedEmbedding.injective
      have e1 := hb w₁
      have e2 := hb w₂
      exact e1.trans e2.symm
    have := topologicalKrullDim_zero_of_discreteTopology Θ.subscheme
    rw [hdim] at this
    exact absurd this (by decide)
  · -- genus 1: a disjoint translate, so `M · M = 0`
    obtain ⟨y, hy⟩ := exists_notMem_support B hB Θ hdim
    obtain ⟨x, hx⟩ := exists_disjoint_transl_of_genus_one B Θ ⟨y, hy⟩
      (normalizationOverField k g ≫ g) h1 incl hι hrange
    exact hMM (selfInt_eq_zero_of_disjoint' B h2 hd M t Θ rfl hdim x hx)

end Main

end RamanujanWeil.Arith.TDichR9

open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace RamanujanWeil.Arith.Deuring.Geom.G7.TDichR9H6

section Level

set_option linter.unusedSectionVars false

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil
  RamanujanWeil.Arith.Deuring.Geom.G7.LevelIface Stacks.Groupoids
  RamanujanWeil.Arith.Deuring.Geom.G7.TDichR4P3 RamanujanWeil.Arith.TDichR5G1
  RamanujanWeil.Arith.Deuring.Geom.G7.TDichR5G1 RamanujanWeil.Arith.TDichR6G4
  RamanujanWeil.Arith.Deuring.Geom.G7.TDichR6G4 RamanujanWeil.Arith.Deuring.Geom.G7.TDichR7H1

variable {K : Type u} [Field K] [Fintype K] {W W' : WeierstrassCurve K} [W.IsElliptic]
  [W'.IsElliptic] {S : Jac.JacSite W} {S' : Jac.JacSite W'}

/-- **Leaf H6 (dichotomy): `not_low_genus`.** For the level quotient `B = (J × J')/Γ_n` with its
level polarization `L = P.L` and `0 ≠ t ∈ Γ(B, L)` whose zero scheme `Θ = Z(t)` is integral, the
normalization `Θ^ν → Θ` does not have genus `≤ 1`. -/
theorem not_low_genus_level {ℓ : ℕ} (hℓ : ℓ.Prime) (hk : IsUnit (ℓ : AlgebraicClosure K))
    {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))}
    {hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)} {n : ℕ} {G : Glue (Γ ℓ v n)}
    (P : LevelPolarization S S' v hv n G) :
    letI := isInvertible_L P
    ∀ (t : Γ(P.L, ⊤)) (_ : t ≠ 0),
      IsIntegral (Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subscheme →
      ¬ genus (normalizationOverField (AlgebraicClosure K)
            ((Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subschemeι ≫ G.B.hom) ≫
          (Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subschemeι ≫ G.B.hom) ≤ 1 := by
  let := isInvertible_L P
  intro t ht hint
  exact TDichR9.not_low_genus G.B (abDim_B hℓ G) (topologicalKrullDim_B hℓ G).le
    (fun sX _ _ _ h0 φ hφ => H3.P1_to_B_const G hℓ hk sX h0 φ hφ) P.L t ht hint
    (by rw [L_sq_eq_two hℓ hk P]; norm_num)

/-- **Leaf H6 combined with leaves G4 and H5.** If `Θ = Z(t)` has a unique one-dimensional
component, of multiplicity one, then `Θ` is integral and its normalization has genus `≥ 2`;
with H5, `Θ` is smooth over `K̄`. -/
theorem smooth_level_of_mult {ℓ : ℕ} (hℓ : ℓ.Prime) (hk : IsUnit (ℓ : AlgebraicClosure K))
    {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))}
    {hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)} {n : ℕ} {G : Glue (Γ ℓ v n)}
    (P : LevelPolarization S S' v hv n G) :
    letI := isInvertible_L P
    haveI := isIntegral_B G
    ∀ (t : Γ(P.L, ⊤)) (_ : t ≠ 0),
      (∃ W, (∀ W', W' = W) ∧ compMult P.L t W = 1) →
      Smooth ((Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subschemeι ≫ G.B.hom) := by
  let := isInvertible_L P
  have := isIntegral_B G
  intro t ht h
  have hint := (theta_integral_level hℓ P t ht h).1
  rcases TDichR8H5.theta_smooth_or_low_level hℓ hk P t ht hint with hs | hl
  · exact hs
  · exact absurd hl (not_low_genus_level hℓ hk P t ht hint)

end Level

end RamanujanWeil.Arith.Deuring.Geom.G7.TDichR9H6

