import RamanujanWeil.Arith.TDichR4_G2
import RamanujanWeil.Arith.TDichR3_N2
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorIntersectionProper
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionCorrespondence
import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafPullback
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFactorization
import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.ZeroSchemeVanishing
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.DenseRationalPoints
import StacksFrontier.AlgebraicGeometry.Picard.TorsionSmoothProjectiveCurve.PicardFunctorPoints

open AlgebraicGeometry CategoryTheory Opposite
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.TDichR5N3

open RamanujanWeil.Arith.TDichR3N2 Stacks.Groupoids

attribute [local instance] isInvertible_pullback'

/-- The one-term family `![P]` consists of invertible modules. -/
instance isInvertible_vecOne {X : Scheme.{u}} (P : X.Modules)
    [hP : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P] (q : Fin 1) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (![P] q) := by
  fin_cases q
  exact hP

section General

variable (k : Type u) [Field k] {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  (i : Z ⟶ X) [IsClosedImmersion i]

/-- **[Stacks, Tag 0BEU] at a regular section.** If the restriction of `L 0` to `Z` has a regular
section `t`, then `(L_0 ⋯ L_d · Z) = (L_1 ⋯ L_d · Z(t))`. -/
theorem intersectionNumber_eq_of_isRegularSection (d : ℕ)
    (hd : topologicalKrullDim Z ≤ (d + 1 : ℕ)) (L : Fin (d + 1) → X.Modules)
    [∀ t, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L t)]
    (t : ((Scheme.Modules.pullback i).obj (L 0)).sections)
    (ht : IsRegularSection Z.sheaf.obj Z.ringCatSheaf.property t)
    (hdE : topologicalKrullDim
      (zeroScheme Z ((Scheme.Modules.pullback i).obj (L 0)) (t.eval (op ⊤))).subscheme ≤
        (d : WithBot ℕ∞)) :
    intersectionNumber k f i (d + 1) hd L =
      intersectionNumber k f
        ((zeroScheme Z ((Scheme.Modules.pullback i).obj (L 0)) (t.eval (op ⊤))).subschemeι ≫ i)
        d hdE (fun j : Fin d => L j.succ) := by
  haveI := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Z _ t).mpr ht
  exact intersectionNumber_eq_of_isEffectiveCartierDivisor k f i d hd L _ hdE
    (invertibleSheafIsoZeroSchemeOfIsRegularSection _ t ht)

/-- `dim_k Γ(E, 𝒪_E)` for a closed subscheme `E` of `Y`, where `Y ⟶ X ⟶ Spec k` gives the
`k`-structure (exactly the algebra structure used by
`intersectionNumber_zero_eq_finrank_globalSections`). -/
def subFinrank {Y : Scheme.{u}} (h : Y ⟶ X) (E : Y.IdealSheafData) : ℕ :=
  letI : Algebra k Γ(E.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ ((E.subschemeι ≫ h) ≫ f).appTop).hom.toAlgebra
  Module.finrank k Γ(E.subscheme, ⊤)

/-- **Intersection of an invertible module with an integral curve** ([Stacks, Tags 0BEU, 0AYT]).
Let `Z ⊆ X` be an integral closed subscheme of dimension `≤ 1` of a proper `k`-scheme and `M`
invertible with a global section `s` whose restriction to `Z` is nonzero. Then `(M · Z)` is the
`k`-dimension of the ring of global sections of the scheme-theoretic intersection
`Z(s) ∩ Z = Z(s).comap i` (which equals `Z(s|_Z)` by [Stacks, Tag 0B6Y]). -/
theorem intersectionNumber_curve_eq_finrank [IsIntegral Z]
    (hd : topologicalKrullDim Z ≤ ((0 + 1 : ℕ) : WithBot ℕ∞)) (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] (s : Γ(M, ⊤))
    (hs : pullbackGlobalSections i M s ≠ 0) :
    intersectionNumber k f i 1 hd ![M] = (subFinrank k f i ((zeroScheme X M s).comap i) : ℤ) := by
  let M' := (Scheme.Modules.pullback i).obj M
  let t := Stacks.Divisors.sectionsOfTop M' (pullbackGlobalSections i M s)
  have ht : IsRegularSection Z.sheaf.obj Z.ringCatSheaf.property t :=
    isRegularSection_of_eval_top_ne_zero M' t (by rwa [Stacks.Divisors.sectionsOfTop_eval_top])
  have hE : zeroScheme Z M' (t.eval (op ⊤)) = (zeroScheme X M s).comap i := by
    rw [Stacks.Divisors.sectionsOfTop_eval_top]
    exact Stacks.Divisors.zeroScheme_pullback i M s
  haveI := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Z M' t).mpr ht
  have hdE := topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k f i 0 hd
    (zeroScheme Z M' (t.eval (op ⊤)))
  rw [intersectionNumber_eq_of_isRegularSection k f i 0 hd ![M] t ht hdE]
  exact (intersectionNumber_zero_eq_finrank_globalSections k f
    ((zeroScheme Z M' (t.eval (op ⊤))).subschemeι ≫ i) hdE _).trans
    (congrArg (fun n : ℕ => (n : ℤ)) (congrArg (subFinrank k f i) hE))

/-- If `D ⊄ Z(s)` scheme-theoretically (`¬ Z(s) ≤ D` as ideal sheaves), then `s|_D ≠ 0`. -/
theorem pullbackGlobalSections_ne_zero_of_not_le (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] (s : Γ(M, ⊤))
    (D : X.IdealSheafData) (hCD : ¬ zeroScheme X M s ≤ D) :
    pullbackGlobalSections D.subschemeι M s ≠ 0 := by
  intro h0
  obtain ⟨g, hg⟩ := (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X M s _).mp h0
  apply hCD
  have h1 := Scheme.Hom.le_ker_comp g (zeroScheme X M s).subschemeι
  rw [hg, Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι] at h1
  exact h1

/-- **Leaf N3, first half.** For an integral curve `D` on a proper `k`-scheme and an invertible
`M = 𝒪(C)` with section `s` cutting out `C = Z(s)`, with `D ⊄ C`:
`(M · D) = dim_k Γ(C ∩ D, 𝒪) ≥ 0`, where `C ∩ D = C.comap (D ↪ X)`. -/
theorem curve_int_nonneg (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] (s : Γ(M, ⊤))
    (D : X.IdealSheafData) [IsIntegral D.subscheme]
    (hd : topologicalKrullDim D.subscheme ≤ ((1 : ℕ) : WithBot ℕ∞))
    (hCD : ¬ zeroScheme X M s ≤ D) :
    0 ≤ intersectionNumber k f D.subschemeι 1 hd ![M] ∧
    intersectionNumber k f D.subschemeι 1 hd ![M] =
      (subFinrank k f D.subschemeι ((zeroScheme X M s).comap D.subschemeι) : ℤ) := by
  have h := intersectionNumber_curve_eq_finrank k f D.subschemeι hd M s
    (pullbackGlobalSections_ne_zero_of_not_le M s D hCD)
  exact ⟨h ▸ Int.natCast_nonneg _, h⟩

end General

/-! ### Self-intersection of a curve on an abelian surface -/

section Surface

open RamanujanWeil.Arith.Deuring.Geom.G7

variable {k : Type u} [Field k] [IsAlgClosed k] (B : Over (Spec (.of k))) [GrpObj B]
  [AlgebraicGeometry.IsAbelianVariety k B]

/-- `t_x(c) = x · c` on points. -/
theorem pt_comp_transl (c x : Pt B) : c ≫ LevelDescent.transl x = x * c := by
  rw [LevelDescent.transl, MonObj.comp_mul, Category.comp_id, ← Category.assoc,
    SemiCartesianMonoidalCategory.toUnit_unique (c ≫ SemiCartesianMonoidalCategory.toUnit B) (𝟙 _), Category.id_comp]

/-- A closed subscheme of dimension `1` of a surface is not everything. -/
theorem exists_notMem_support (hB : topologicalKrullDim B.left = ((2 : ℕ) : WithBot ℕ∞))
    (C : B.left.IdealSheafData) (hdim : topologicalKrullDim C.subscheme = ((1 : ℕ) : WithBot ℕ∞)) :
    ∃ y : B.left, y ∉ (C.support : Set B.left) := by
  by_contra h
  push_neg at h
  have hsurj : Function.Surjective C.subschemeι := fun y => by
    have hy : y ∈ Set.range C.subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]; exact h y
    exact hy
  have hhomeo : IsHomeomorph C.subschemeι :=
    isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨C.subschemeι.isClosedEmbedding.toIsEmbedding, hsurj⟩
  have := IsHomeomorph.topologicalKrullDim_eq _ hhomeo
  rw [hdim, hB] at this
  exact absurd (by exact_mod_cast this : (1 : ℕ) = 2) (by norm_num)

/-- **Moving a curve by a translation.** For an integral curve `C` on an abelian surface there is
`x ∈ B(k)` such that `C ⊄ t_x^{-1}(C)`, i.e. `t_x ∘ ι_C` does not factor through `C`. (Take a
rational point `c ∈ C` and a rational point `b ∉ C`, and `x = b c⁻¹`.) -/
theorem exists_transl_not_factor (hB : topologicalKrullDim B.left = ((2 : ℕ) : WithBot ℕ∞))
    (C : B.left.IdealSheafData) [IsIntegral C.subscheme]
    (hdim : topologicalKrullDim C.subscheme = ((1 : ℕ) : WithBot ℕ∞)) :
    ∃ x : Pt B, ¬ ∃ g : C.subscheme ⟶ C.subscheme,
      g ≫ C.subschemeι = C.subschemeι ≫ (LevelDescent.transl x).left := by
  obtain ⟨y0, hy0⟩ := exists_notMem_support B hB C hdim
  haveI : IrreducibleSpace B.left := GeometricallyIrreducible.irreducibleSpace_of_subsingleton B.hom
  haveI : Nonempty B.left := ⟨y0⟩
  have hdense := dense_setOf_rationalPoint_notMem k B.hom C.support.isClosed ⟨y0, hy0⟩
  obtain ⟨y, ⟨p, hp, rfl⟩, hpy⟩ := hdense.nonempty
  haveI : CompactSpace B.left := QuasiCompact.compactSpace_of_compactSpace B.hom
  haveI : CompactSpace C.subscheme := C.subschemeι.isClosedEmbedding.compactSpace
  haveI : Nonempty C.subscheme := IsIntegral.nonempty
  obtain ⟨σ, hσ⟩ := Stacks.PicardFunctor.exists_section_of_isAlgClosed k (C.subschemeι ≫ B.hom)
  let b : Pt B := Over.homMk p (by rw [hp]; rfl)
  let c : Pt B := Over.homMk (σ ≫ C.subschemeι) (by rw [Category.assoc, hσ]; rfl)
  refine ⟨b * c⁻¹, ?_⟩
  rintro ⟨g, hg⟩
  have key : (c ≫ LevelDescent.transl (b * c⁻¹)).left = p := by
    rw [pt_comp_transl, inv_mul_cancel_right]; rfl
  have hp' : p = (σ ≫ g) ≫ C.subschemeι := by
    rw [← key, Over.comp_left, Category.assoc, hg]
    rfl
  apply hpy
  have hmem : p (IsLocalRing.closedPoint k) ∈ Set.range C.subschemeι :=
    ⟨(σ ≫ g) (IsLocalRing.closedPoint k), by rw [hp']; rfl⟩
  rwa [Scheme.IdealSheafData.range_subschemeι] at hmem

theorem not_factor_of_eq {X : Scheme.{u}} {C E : X.IdealSheafData} (hE : E = C) (T : X ⟶ X)
    (hx : ¬ ∃ g : C.subscheme ⟶ C.subscheme, g ≫ C.subschemeι = C.subschemeι ≫ T) :
    ¬ ∃ g : E.subscheme ⟶ C.subscheme, g ≫ C.subschemeι = (E.subschemeι ≫ 𝟙 X) ≫ T := by
  subst hE; simpa using hx

theorem isIntegral_of_eq {X : Scheme.{u}} {C E : X.IdealSheafData} (hE : E = C)
    [IsIntegral C.subscheme] : IsIntegral E.subscheme := by
  subst hE; infer_instance

theorem dim_of_eq {X : Scheme.{u}} {C E : X.IdealSheafData} (hE : E = C) (n : ℕ)
    (h : topologicalKrullDim C.subscheme = (n : WithBot ℕ∞)) :
    topologicalKrullDim E.subscheme ≤ (n : WithBot ℕ∞) := by
  subst hE; exact h.le

attribute [local instance] isInvertible_vecTwo

/-- **Leaf N3, second half: `C² ≥ 0`.** Let `B` be an abelian surface over an algebraically closed
field, `M` invertible with a global section `s` whose zero scheme `C = Z(s)` is an integral
curve. Then `(M · M) ≥ 0`. Proof: choose `x` with `C ⊄ t_x^{-1}C`; by N2,
`(M · M) = (M · t_x^*M)`; by Tag 0BEU this is `(t_x^*M · C)`, which is
`dim_k Γ(t_x^{-1}C ∩ C, 𝒪) ≥ 0`. -/
theorem selfInt_nonneg (h2 : abelianVarietyDimension B = 2)
    (hd : topologicalKrullDim B.left ≤ ((2 : ℕ) : WithBot ℕ∞))
    (M : B.left.Modules) [hM : SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 M]
    (s : Γ(M, ⊤)) [IsIntegral (zeroScheme B.left M s).subscheme]
    (hdim : topologicalKrullDim (zeroScheme B.left M s).subscheme = ((1 : ℕ) : WithBot ℕ∞)) :
    0 ≤ intersectionNumber k B.hom (𝟙 B.left) 2 hd ![M, M] := by
  have hB : topologicalKrullDim B.left = ((2 : ℕ) : WithBot ℕ∞) := by
    rw [topologicalKrullDim_eq_abelianVarietyDimension B, h2]
  haveI : IsIntegral B.left := GeometricallyIntegral.isIntegral_of_subsingleton B.hom
  obtain ⟨x, hx⟩ := exists_transl_not_factor B hB (zeroScheme B.left M s) hdim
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
    exact not_factor_of_eq hE _ hx
      ((pullbackSection_eq_zero_iff_factorsThrough_zeroScheme B.left M s _).mp h0)
  have hcurve := intersectionNumber_curve_eq_finrank k B.hom
    ((zeroScheme B.left M1 (t.eval (op ⊤))).subschemeι ≫ 𝟙 B.left) hdE T
    (pullbackGlobalSections (LevelDescent.transl x).left M s) hne
  exact le_of_le_of_eq (Int.natCast_nonneg _) (hcongr.trans hcurve).symm

/-- **Leaf N3, `C² ≥ 0`, for an integral curve given as an ideal sheaf** (the G2 form): every
integral curve `C` on an abelian surface is `Z(s)` for an invertible `M = 𝒪(C)` (leaf G2), and
`(M · M) ≥ 0`. -/
theorem selfInt_nonneg_curve (h2 : abelianVarietyDimension B = 2)
    (hd : topologicalKrullDim B.left ≤ ((2 : ℕ) : WithBot ℕ∞))
    (C : B.left.IdealSheafData) [IsIntegral C.subscheme]
    (hdim : topologicalKrullDim C.subscheme = ((1 : ℕ) : WithBot ℕ∞)) :
    ∃ (M : B.left.Modules) (_ : SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 M)
      (s : Γ(M, ⊤)), Stacks.RegularSectionSequence.zeroScheme B.left M s = C ∧
      0 ≤ intersectionNumber k B.hom (𝟙 B.left) 2 hd ![M, M] := by
  obtain ⟨-, M, hM, s, hs⟩ := TDichR4G2.curve_cartier_abelian B h2 C hdim
  refine ⟨M, hM, s, hs, ?_⟩
  have hC : zeroScheme B.left M s = C := hs
  haveI : IsIntegral (zeroScheme B.left M s).subscheme := isIntegral_of_eq hC
  exact selfInt_nonneg B h2 hd M s (by rw [hC]; exact hdim)

end Surface

end RamanujanWeil.Arith.TDichR5N3
