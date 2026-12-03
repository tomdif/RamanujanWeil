import RamanujanWeil.Arith.DeuringG1Abel
import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.AbelJacobi
import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicardBasePoints
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.SliceFiniteProducts
import StacksFrontier.AlgebraicGeometry.PicardScheme.Jacobian.FamilyOfRationalPoints
import StacksFrontier.AlgebraicGeometry.Picard.AbelMapSurjective
import StacksFrontier.AlgebraicGeometry.Picard.DegreeAtLeastGenus
import StacksFrontier.AlgebraicGeometry.Picard.HilbertAbelMap

/-!
# A13a: the Abel sum `X × X ⟶ J` is surjective on `k`-points (genus two)

Let `X` be a smooth projective geometrically irreducible curve of genus `2` over an
algebraically closed field `k`, with a rational point `c₀`, and let `J = Pic⁰_{X/k}` with
Abel–Jacobi map `aj : X ⟶ J`, `c ↦ 𝒪(c − c₀)`. Every `k`-point `j` of `J` is
`aj(x) · aj(y)` for two `k`-points `x, y` of `X`.

Proof: `j` is a degree-zero class `ζ` on `X`; `ζ + 2[c₀]` has degree `2 = g`, so by
Riemann–Roch it is `𝒪(D)` for an effective divisor of degree `2`
(`exists_isEffectiveCartierDivisor_of_genus_le_invertibleCurveDegree`). Over an algebraically
closed field, `D = [x] + [y]` (`Stacks.Hilbert.exists_familyOfPoints_eq`), and
`[x] + [y] − 2[c₀] = aj(x) + aj(y)`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.TAlbR2A13a

open Stacks.PicardFunctor Stacks.Hilbert

section Families

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 _)

/-- The graph `[x]` of a `T`-point `x` of `X`, as a degree-one family over `T`. -/
abbrev ptFam (T : BigFppfOver B (Spec (.of k)) hk)
    (x : (Over.mk (B.inclusion.map T.hom) : Over (B.inclusion.obj (B.obj hk))) ⟶
      curveOver B hX hk f) :
    HilbertFamily (curveOver B hX hk f) (Over.mk (B.inclusion.map T.hom)) 1 :=
  Deuring.Geom.Abel.Hilb.pointFamily (curveOver B hX hk f) rfl x

/-- Pulling back the class of a graph along `m : T' ⟶ T` gives the class of the graph of the
composite. -/
theorem picardMap_ptFam {T T' : BigFppfOver B (Spec (.of k)) hk} (m : T' ⟶ T)
    (x : (Over.mk (B.inclusion.map T.hom) : Over (B.inclusion.obj (B.obj hk))) ⟶
      curveOver B hX hk f) :
    picardMap B hX hk f m (ptFam B hX hk f T x).picardClass =
      (ptFam B hX hk f T' (testMap B hk m ≫ x)).picardClass := by
  refine HilbertFamily.schemePullbackClass_picardClass (ptFam B hX hk f T x)
    (ptFam B hX hk f T' (testMap B hk m ≫ x)) (Stacks.PicardFunctor.baseChangeMap B hX hk f m) ?_
  have := isClosedImmersion_pointGraph_of_isSeparated (curveOver B hX hk f) _ x
  exact (pointIdeal_comap_familyBaseChangeMap (curveOver B hX hk f) (testMap B hk m) x).symm

theorem diagonalFamily_eq :
    diagonalFamily B hX hk f = ptFam B hX hk f (curveObj B hX hk f) (𝟙 _) :=
  HilbertFamily.ext rfl

theorem constantFamily_eq :
    constantFamily B hX hk f σ hσ =
      ptFam B hX hk f (curveObj B hX hk f) (constantPoint B hX hk f σ hσ) :=
  HilbertFamily.ext rfl

omit [GeometricallyIrreducible (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)] in
include hσ in
/-- The constant point `c₀` composed with any point over the base is `c₀`. -/
theorem testMap_comp_constantPoint (m : baseObj B hk ⟶ curveObj B hX hk f) :
    testMap B hk m ≫ constantPoint B hX hk f σ hσ =
      testMap B hk (Deuring.Geom.Abel.basePt B hX hk f σ hσ) := by
  apply Over.OverMorphism.ext
  show B.inclusion.map m.left ≫ (B.inclusion.map f ≫ σ) =
    B.inclusion.map (B.inclusion.preimage (X := B.obj hk) (Y := B.obj hX) σ)
  rw [Functor.map_preimage, ← Category.assoc, ← Functor.map_comp]
  have hw : m.left ≫ f = 𝟙 (B.obj hk) := Over.w m
  rw [hw]
  exact Category.id_comp σ

variable [(picardFunctor B hX hk f).IsRepresentable]

/-- **The point of `Pic⁰` of `m ≫ aj`** is `[m] − [c₀ ∘ m]` (any genus). -/
theorem jacobianHomAddEquiv_comp_abelJacobi_ptFam {T : BigFppfOver B (Spec (.of k)) hk}
    (m : T ⟶ curveObj B hX hk f) :
    ((jacobianHomAddEquiv B hX hk f σ hσ T
        (Additive.ofMul ((Over.post (X := B.obj hk) B.inclusion).map m ≫
          abelJacobi B hX hk f σ hσ))) : (picardFunctor B hX hk f).obj (op T)) =
      familyClass B hX hk f T (ptFam B hX hk f T (testMap B hk m)) -
        familyClass B hX hk f T
          (ptFam B hX hk f T (testMap B hk m ≫ constantPoint B hX hk f σ hσ)) := by
  rw [abelJacobi, classifyingMap_comp, jacobianHomAddEquiv_classifyingMap]
  show (toPicardFunctor B hX hk f).app (op T)
    (picardMap B hX hk f m (abelJacobiClass B hX hk f σ hσ)) = _
  have hsub : ∀ a b : picardAt B hX hk f (curveObj B hX hk f),
      picardMap B hX hk f m (a - b) = picardMap B hX hk f m a - picardMap B hX hk f m b :=
    fun a b => map_sub (Stacks.Picard.schemePullbackClassHom (Stacks.PicardFunctor.baseChangeMap B hX hk f m)) a b
  rw [abelJacobiClass, diagonalFamily_eq, constantFamily_eq B hX hk f σ hσ, hsub,
    picardMap_ptFam, picardMap_ptFam, Category.comp_id, ← toPicardFunctorHom_apply, map_sub]
  rfl

/-- The fibre degree of a graph is one. -/
theorem curveFibreDegree_ptFam (T : BigFppfOver B (Spec (.of k)) hk)
    (x : (Over.mk (B.inclusion.map T.hom) : Over (B.inclusion.obj (B.obj hk))) ⟶
      curveOver B hX hk f) (t : (BigFppfOver.toScheme B (Spec (.of k)) hk).obj T) :
    curveFibreDegree B hX hk f σ hσ T (familyClass B hX hk f T (ptFam B hX hk f T x)) t = 1 := by
  have h := curveFibreDegree_familyClass B hX hk f σ hσ T (ptFam B hX hk f T x) t
  exact h.trans (by norm_num)

end Families

section Field

open Stacks.FibreCohomology in
/-- Over a field, if the fibre Euler characteristic of an invertible module `L` on a curve of
genus `g` is `n`, then `deg L = n - 1 + g` (copy of a private Stacks lemma). -/
theorem invertibleCurveDegree_eq_of_fibreCohomology' {K : Type u} [Field K] {Z : Scheme.{u}}
    (fZ : Z ⟶ Spec (.of K)) [IsProper fZ] [IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ fZ.appTop)]
    (hdim : topologicalKrullDim Z ≤ 1) (L : Z.Modules) [L.IsQuasicoherent]
    [AlgebraicGeometry.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L]
    (s : Spec (.of K)) {n : ℤ}
    (hχ : (Module.finrank ((Spec (.of K)).residueField s) (fibreCohomology fZ L s 0) : ℤ) -
      Module.finrank ((Spec (.of K)).residueField s) (fibreCohomology fZ L s 1) = n) :
    invertibleCurveDegree K fZ hdim L = n - 1 + genus fZ := by
  have hχ' : (Module.finrank K (cohomologyOverField K fZ L 0) : ℤ) -
      Module.finrank K (cohomologyOverField K fZ L 1) = n := by
    rwa [Stacks.AbelMap.finrank_cohomologyOverField_eq_fibreCohomology fZ L s 0,
      Stacks.AbelMap.finrank_cohomologyOverField_eq_fibreCohomology fZ L s 1]
  rw [invertibleCurveDegree_eq_sub_of_isZero K fZ hdim L
    (isZero_cohomologyOverField_of_two_le' K fZ hdim L)
    (isZero_cohomologyOverField_of_two_le' K fZ hdim _),
    finrank_cohomologyOverField_unit_zero_eq_one fZ,
    ← genus_eq_finrank_cohomologyOverField_unit_one' K fZ]
  show (Module.finrank K (cohomologyOverField K fZ L 0) : ℤ) -
    Module.finrank K (cohomologyOverField K fZ L 1) - _ = _
  rw [hχ']
  ring

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 _)

include σ hσ in
/-- **Riemann–Roch on `k`-points**: a point of `Pic_{X/k}(Spec k)` of degree `d ≥ g` is the
class of a degree-`d` effective divisor on `X`. -/
theorem exists_family_of_mem {d : ℕ} (hdg : genus (B.inclusion.map f) ≤ d)
    (y : (picardFunctor B hX hk f).obj (op (baseObj B hk)))
    (hy : y ∈ (curveDegreeSubfunctor B hX hk f σ hσ d).obj (op (baseObj B hk))) :
    ∃ D : HilbertFamily (curveOver B hX hk f)
        (Over.mk (B.inclusion.map (baseObj B hk).hom)) d,
      familyClass B hX hk f (baseObj B hk) D = y := by
  obtain ⟨L, hL, hcls, hχ⟩ := Stacks.AbelMap.exists_isInvertible_of_mem B hX hk f σ hσ
    (isDegreeComponent_curveDegreeSubfunctor B hX hk f σ hσ d) (baseObj B hk) ⟨y, hy⟩
  let T := baseObj B hk
  let fT : Stacks.PicardFunctor.baseChange B hX hk f T ⟶ Spec (.of k) :=
    pullback.snd (B.inclusion.map f) (B.inclusion.map T.hom)
  let : Algebra k k := (Spec.preimage (B.inclusion.map T.hom)).hom.toAlgebra
  have hZ : IsPullback (pullback.fst (B.inclusion.map f) (B.inclusion.map T.hom)) fT
      (B.inclusion.map f) (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
    have : Spec.map (CommRingCat.ofHom (algebraMap k k)) = B.inclusion.map T.hom :=
      Spec.map_preimage _
    rw [this]
    exact IsPullback.of_hasPullback _ _
  have := Stacks.AbelMap.isProper_of_isPullback (B.inclusion.map f) _ fT hZ
  have := Stacks.AbelMap.isIntegral_of_isPullback (B.inclusion.map f) _ fT hZ
  have := Stacks.AbelMap.isIso_globalSections_of_isPullback (B.inclusion.map f) _ fT hZ
  have hdim : topologicalKrullDim (Stacks.PicardFunctor.baseChange B hX hk f T) ≤ 1 :=
    (Stacks.AbelMap.topologicalKrullDim_eq_one_of_isPullback (B.inclusion.map f) _ fT hZ).le
  have hgen : genus fT = genus (B.inclusion.map f) :=
    genus_baseChange k k _ fT (B.inclusion.map f) hZ
  have := Stacks.Picard.isQuasicoherent_of_isInvertible L hL
  have hL' : AlgebraicGeometry.SheafOfModules.IsInvertible
      (Stacks.PicardFunctor.baseChange B hX hk f T).presheaf (Stacks.PicardFunctor.baseChange B hX hk f T).ringCatSheaf.2 L :=
    (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible _ _ _).mp hL
  obtain ⟨s⟩ : Nonempty (Spec (.of k)) := inferInstance
  have hdeg : invertibleCurveDegree k fT hdim L = d := by
    rw [invertibleCurveDegree_eq_of_fibreCohomology' fT hdim L s (hχ s), hgen]
    ring
  obtain ⟨D, d', hD, ⟨e⟩, hflf, hd'⟩ :=
    exists_isEffectiveCartierDivisor_of_genus_le_invertibleCurveDegree k fT hdim L
      (by rw [hdeg, hgen]; exact_mod_cast hdg)
  obtain rfl : d' = d := by
    rw [hdeg] at hd'
    exact_mod_cast hd'
  refine ⟨⟨D, hflf⟩, Eq.trans ?_ hcls⟩
  dsimp only [familyClass]
  rw [HilbertFamily.picardClass_eq _ hD]
  congr 1
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2 ⟨e.symm⟩

end Field

section Main

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 _)
  [(picardFunctor B hX hk f).IsRepresentable] [IsAlgClosed k]

/-- The class of `[x₁] + [x₂]` is `[x₁] + [x₂]` in the Picard functor. -/
theorem familyClass_familyOfPoints_two
    (x : Fin 2 → ((Over.mk (B.inclusion.map (baseObj B hk).hom) :
      Over (B.inclusion.obj (B.obj hk))) ⟶ curveOver B hX hk f)) :
    familyClass B hX hk f (baseObj B hk)
        (familyOfPoints (curveOver B hX hk f) (Over.mk (B.inclusion.map (baseObj B hk).hom)) x) =
      familyClass B hX hk f (baseObj B hk) (ptFam B hX hk f (baseObj B hk) (x 0)) +
        familyClass B hX hk f (baseObj B hk) (ptFam B hX hk f (baseObj B hk) (x 1)) := by
  have hid : (familyOfPoints (curveOver B hX hk f)
      (Over.mk (B.inclusion.map (baseObj B hk).hom)) x).ideal =
      ((ptFam B hX hk f (baseObj B hk) (x 0)).add (ptFam B hX hk f (baseObj B hk) (x 1))).ideal := by
    rw [familyOfPoints_ideal, Fin.prod_univ_two]
    rfl
  have hpc : (familyOfPoints (curveOver B hX hk f)
      (Over.mk (B.inclusion.map (baseObj B hk).hom)) x).picardClass =
      abelClass ((ptFam B hX hk f (baseObj B hk) (x 0)).add
        (ptFam B hX hk f (baseObj B hk) (x 1))) :=
    Stacks.Divisors.picardClass_congr hid
  rw [abelClass_add] at hpc
  show (toPicardFunctor B hX hk f).app (op (baseObj B hk)) _ = _
  rw [hpc, ← toPicardFunctorHom_apply, map_add]
  rfl

/-- **Site form of A13a.** Every `k`-point of `J` (as a morphism from the base object) is
`aj(x₁) · aj(x₂)`. -/
theorem exists_sum_site (hg : genus (B.inclusion.map f) = 2)
    (ψ : (Over.post (X := B.obj hk) B.inclusion).obj (baseObj B hk) ⟶
      (jacobianGrp B hX hk f σ hσ).X) :
    ∃ m₁ m₂ : baseObj B hk ⟶ curveObj B hX hk f,
      ψ = ((Over.post (X := B.obj hk) B.inclusion).map m₁ ≫ abelJacobi B hX hk f σ hσ) *
        ((Over.post (X := B.obj hk) B.inclusion).map m₂ ≫ abelJacobi B hX hk f σ hσ) := by
  set ζ := jacobianHomAddEquiv B hX hk f σ hσ (baseObj B hk) (Additive.ofMul ψ) with hζ
  set c := familyClass B hX hk f (baseObj B hk)
    (ptFam B hX hk f (baseObj B hk) (testMap B hk (Deuring.Geom.Abel.basePt B hX hk f σ hσ))) with hc
  have hy : (ζ : (picardFunctor B hX hk f).obj (op (baseObj B hk))) + c + c ∈
      (curveDegreeSubfunctor B hX hk f σ hσ ((2 : ℕ) : ℤ)).obj (op (baseObj B hk)) := by
    intro t
    have h0 : fibreDegree B hX hk f σ hσ (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ) (baseObj B hk)
        (ζ : (picardFunctor B hX hk f).obj (op (baseObj B hk))) t = 0 := ζ.2 t
    have h1 : fibreDegree B hX hk f σ hσ (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ) (baseObj B hk)
        c t = 1 :=
      curveFibreDegree_ptFam B hX hk f σ hσ (baseObj B hk)
        (testMap B hk (Deuring.Geom.Abel.basePt B hX hk f σ hσ)) t
    show fibreDegree B hX hk f σ hσ (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ) (baseObj B hk) _ t = _
    rw [fibreDegree_add, fibreDegree_add, h0, h1]
    norm_num
  obtain ⟨D, hD⟩ := exists_family_of_mem B hX hk f σ hσ (d := 2) (by rw [hg]) _ hy
  obtain ⟨x, hx⟩ := exists_familyOfPoints_eq (curveOver B hX hk f) 2 D
  let m : Fin 2 → ((baseObj B hk) ⟶ curveObj B hX hk f) := fun i =>
    baseObjHomOfSection B hk (curveObj B hX hk f) (x i).left (Over.w (x i))
  have htm : ∀ i, testMap B hk (m i) = x i := fun i =>
    Over.OverMorphism.ext (Functor.map_preimage B.inclusion (X := B.obj hk) (Y := B.obj hX) (x i).left)
  refine ⟨m 0, m 1, ?_⟩
  apply Additive.ofMul.injective
  apply (jacobianHomAddEquiv B hX hk f σ hσ (baseObj B hk)).injective
  apply Subtype.ext
  rw [ofMul_mul, map_add, AddSubgroup.coe_add, jacobianHomAddEquiv_comp_abelJacobi_ptFam,
    jacobianHomAddEquiv_comp_abelJacobi_ptFam, testMap_comp_constantPoint,
    testMap_comp_constantPoint, htm, htm, ← hc]
  have hx' : familyOfPoints (curveOver B hX hk f)
      (Over.mk (B.inclusion.map (baseObj B hk).hom)) x = D := hx
  have hsum := familyClass_familyOfPoints_two B hX hk f x
  rw [hx', hD] at hsum
  change (ζ : (picardFunctor B hX hk f).obj (op (baseObj B hk))) = _
  calc (ζ : (picardFunctor B hX hk f).obj (op (baseObj B hk)))
      = ((ζ : (picardFunctor B hX hk f).obj (op (baseObj B hk))) + c + c) - c - c := by abel
    _ = (familyClass B hX hk f (baseObj B hk) (ptFam B hX hk f (baseObj B hk) (x 0)) +
        familyClass B hX hk f (baseObj B hk) (ptFam B hX hk f (baseObj B hk) (x 1))) - c - c := by
          rw [hsum]
    _ = _ := by abel

omit [IsAlgClosed k] [(picardFunctor B hX hk f).IsRepresentable] in
/-- The image of the base object is the unit `Spec k` (both are terminal). -/
def unitIso : (Over.post (X := B.obj hk) B.inclusion).obj (baseObj B hk) ≅
    𝟙_ (Over (Spec (.of k))) :=
  haveI := preservesTerminal_overPost_bigFppfInclusion B (Spec (.of k)) hk
  ((isTerminalBaseOver B hk).isTerminalObj (Over.post (X := B.obj hk) B.inclusion)).uniqueUpToIso
    CartesianMonoidalCategory.isTerminalTensorUnit

/-- **A13a: the Abel sum `X × X ⟶ J` is surjective on `k`-points** (genus two, `k`
algebraically closed): every `k`-point `j` of `J` is `aj(x) · aj(y)`. -/
theorem surjective_sumAbel (hg : genus (B.inclusion.map f) = 2)
    (j : 𝟙_ (Over (Spec (.of k))) ⟶ (jacobianGrp B hX hk f σ hσ).X) :
    ∃ x y : 𝟙_ (Over (Spec (.of k))) ⟶ curveOver B hX hk f,
      j = (x ≫ abelJacobi B hX hk f σ hσ) * (y ≫ abelJacobi B hX hk f σ hσ) := by
  let i := unitIso B hk
  obtain ⟨m₁, m₂, h⟩ := exists_sum_site B hX hk f σ hσ hg (i.hom ≫ j)
  have hx : ∀ m : baseObj B hk ⟶ curveObj B hX hk f,
      ∃ x : 𝟙_ (Over (Spec (.of k))) ⟶ curveOver B hX hk f,
        x ≫ abelJacobi B hX hk f σ hσ =
          i.inv ≫ ((Over.post (X := B.obj hk) B.inclusion).map m ≫ abelJacobi B hX hk f σ hσ) := by
    intro m
    have h1 := Over.w i.inv
    have h2 : B.inclusion.map m.left ≫ B.inclusion.map f = B.inclusion.map (𝟙 (B.obj hk)) := by
      rw [← Functor.map_comp]
      exact congrArg _ (Over.w m)
    refine ⟨Over.homMk (i.inv.left ≫ B.inclusion.map m.left) ?_, ?_⟩
    · exact (Category.assoc _ _ _).trans ((congrArg (i.inv.left ≫ ·) h2).trans h1)
    · exact Over.OverMorphism.ext (Category.assoc _ _ _)
  obtain ⟨x₁, hx₁⟩ := hx m₁
  obtain ⟨x₂, hx₂⟩ := hx m₂
  refine ⟨x₁, x₂, ?_⟩
  rw [hx₁, hx₂, ← MonObj.comp_mul, ← h, Iso.inv_hom_id_assoc]

end Main

end RamanujanWeil.Arith.TAlbR2A13a

