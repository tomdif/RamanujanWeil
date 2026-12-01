import RamanujanWeil.Arith.TAlbR7_A10
import RamanujanWeil.Arith.TAlbR3_A9b
import RamanujanWeil.Arith.TAlbR4_A9final
import RamanujanWeil.Arith.TDich4_P2
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorIntersectionProper
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PicardForm
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ClosedImmersionTransport
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.ZPowPullbackFormula
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.TorsionDegree
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleQuotients.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

/-!
# Leaf A10 (ThetaAlbanese), round 9: G1′ `InvCurveDegreeTwo` PROVED (the `[2]`-trick)

For a theta curve `ι : X ↪ B` in an abelian surface `B` over `K̄` (`abelianVarietyDimension B = 2`)
cut out as the zero scheme of a nonzero section `s₀` of an invertible `L₀` (the A1 data
`s₀, hs₀, j, hj` of `TAlb1_A1.ThetaCurveGeom.exists_zeroScheme_eq`),
`invCurveDegreeTwo : InvCurveDegreeTwo T S hX hk f hf L₀ hL`, i.e. `deg (ι⁻¹)^* L₀ = 2`
(statement of `TAlbR7_A10`, unchanged). Standard axioms only.

Proof (`x = L·L`, `y = L·[-1]^*L`):
* `intersectionNumber_eq_invertibleCurveDegree` (theta bridge): `(L₀ · M) = deg ι^*M` for every
  invertible `M` on `B` (Stacks 0BEU with `D = Z(s₀)`, `𝒪(D) ≅ L₀`, then 0BEY and the transport
  along `X ≅ Z(s₀)`).
* `picardIntersection_inv_eq` (`[2]`-trick): `[2]^*L₀ = 3L₀ + [-1]^*L₀` in `Pic(B)` (Stacks 0BFF via
  the theorem of the cube), `([n]^*L₀)² = |n|^4 (L₀)²` (Stacks 0BEX + 0BFG, `TDich4_P2`), so
  `16x = 9x + 6y + x` (`bilin_two_trick`, with symmetry `picardIntersection_symm`), `y = x`.
* `curveFibreDegree_baseObj_eq`: the fibre degree over `Spec K̄` is the degree on `X` of the
  pulled-back class (vendored from the unbuildable `CurvePicard/RationalPoints`).
* A9 (`TAlbR4.ThetaCurveGeom.invertibleCurveDegree_pullback_eq_two`): `deg ι^*L₀ = 2`.
So `deg (ι⁻¹)^*L₀ = deg ι^*([-1]^*L₀) = y = x = deg ι^*L₀ = 2`.
-/

universe u

noncomputable section

namespace RamanujanWeil.Arith.TAlbR9G1

/-- Invertibility of the members of a two-term family. -/
instance isInvertible_vecTwo' {X : Scheme.{u}} (A M : X.Modules)
    [hA : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    [hM : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] (j : Fin 2) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (![A, M] j) := by
  fin_cases j
  · exact hA
  · exact hM

/-- **The theta bridge `(L₀ · M) = deg ι^*M`.** If the curve `ι : X ↪ B` is the zero scheme of a
nonzero section `s₀` of an invertible `L₀` on an integral proper surface `B` over `k` (so that
`L₀ = 𝒪(Θ)`, `Θ = ι(X)`), then for every invertible `M` on `B` the intersection number
`(L₀ · M · B)` is the degree of `ι^*M` on `X` (Stacks 0BEU + 0BEY). -/
theorem intersectionNumber_eq_invertibleCurveDegree (k : Type u) [Field k] {Bs X : Scheme.{u}}
    (p : Bs ⟶ Spec (.of k)) [IsProper p] [IsIntegral Bs]
    (hd : topologicalKrullDim Bs ≤ ((2 : ℕ) : WithBot ℕ∞))
    (L₀ : Bs.Modules) [SheafOfModules.IsInvertible Bs.presheaf Bs.ringCatSheaf.2 L₀]
    (s₀ : Γ(L₀, ⊤)) (hs₀ : s₀ ≠ 0)
    (i : X ⟶ Bs) (j : X ≅ (Stacks.RegularSectionSequence.zeroScheme Bs L₀ s₀).subscheme)
    (hj : i = j.hom ≫ (Stacks.RegularSectionSequence.zeroScheme Bs L₀ s₀).subschemeι)
    [IsIntegral X] (hX : topologicalKrullDim X = ((1 : ℕ) : WithBot ℕ∞))
    (M : Bs.Modules) [SheafOfModules.IsInvertible Bs.presheaf Bs.ringCatSheaf.2 M] :
    haveI : IsClosedImmersion i := hj ▸ inferInstance
    haveI : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
        ((Scheme.Modules.pullback i).obj M) :=
      RamanujanWeil.Arith.TAlbR3.isInvertible_pullback i M
    intersectionNumber k p (𝟙 Bs) 2 hd ![L₀, M] =
      invertibleCurveDegree k (i ≫ p) (by rw [hX]; rfl) ((Scheme.Modules.pullback i).obj M) := by
  haveI : IsClosedImmersion i := hj ▸ inferInstance
  haveI hιM : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      ((Scheme.Modules.pullback i).obj M) :=
    RamanujanWeil.Arith.TAlbR3.isInvertible_pullback i M
  have hL₀' : SheafOfModules.IsInvertible Bs.sheaf.obj Bs.ringCatSheaf.property L₀ :=
    ‹SheafOfModules.IsInvertible Bs.presheaf Bs.ringCatSheaf.2 L₀›
  obtain ⟨hE, ⟨e⟩⟩ := RamanujanWeil.Arith.TAlbR3.exists_invertibleSheaf'_iso_zeroScheme L₀ s₀ hs₀
  set Dv := Stacks.RegularSectionSequence.zeroScheme Bs L₀ s₀ with hDv
  haveI hE' : Stacks.Divisors.IsEffectiveCartierDivisor Dv := hE
  have h1 := intersectionNumber_eq_of_isEffectiveCartierDivisor' k p (𝟙 Bs) 1 hd ![L₀, M] Dv
    ((Scheme.Modules.pullbackId Bs).app L₀ ≪≫ e.symm)
  have hdimD : topologicalKrullDim Dv.subscheme ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k p (𝟙 Bs) 1 hd Dv
  have hker : i.ker = Dv := by
    rw [hj, Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]
  have hdimK : topologicalKrullDim i.ker.subscheme ≤ ((1 : ℕ) : WithBot ℕ∞) := hker ▸ hdimD
  have h2 : intersectionNumber k p (Dv.subschemeι ≫ 𝟙 Bs) 1
      (topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k p (𝟙 Bs) 1 hd
        Dv) (fun t : Fin 1 => ![L₀, M] t.succ) =
      intersectionNumber k p i.ker.subschemeι 1 hdimK (fun _ => M) := by
    rw [intersectionNumber_congr_family k p _ 1 _ (M := fun _ => M)
        (funext fun t => by fin_cases t; rfl),
      intersectionNumber_congr_immersion k p (Category.comp_id Dv.subschemeι) 1 _ _]
    exact intersectionNumber_congr_ideal k p hker.symm 1 _ _ _
  have h3 := intersectionNumber_subschemeι_ker_eq k p i 1 hX hdimK (fun _ => M)
  have h4 := intersectionNumber_one_eq_invertibleCurveDegree k (i ≫ p) (𝟙 X)
    (by rw [hX]; rfl) ((Scheme.Modules.pullback i).obj M)
  rw [h1, h2, ← h3, h4]
  have hcomp : ∀ g g' : X ⟶ Spec (.of k), g = g' → ∀ (_ : IsProper g) (_ : IsProper g')
      (h : topologicalKrullDim X ≤ 1) (N : X.Modules)
      [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N],
      invertibleCurveDegree k g h N = invertibleCurveDegree k g' h N := by
    rintro g _ rfl _ _ h N _
    rfl
  haveI : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      ((Scheme.Modules.pullback (𝟙 X)).obj ((Scheme.Modules.pullback i).obj M)) :=
    RamanujanWeil.Arith.TAlbR3.isInvertible_pullback (𝟙 X) _
  refine (hcomp _ _ (Category.id_comp _) inferInstance inferInstance _ _).trans ?_
  exact invertibleCurveDegree_eq_of_iso k (i ≫ p) _
    ((Scheme.Modules.pullbackId X).app ((Scheme.Modules.pullback i).obj M))


/-! ### The `[2]`-trick, as pure bilinear algebra -/

/-- **The `[2]`-trick.** For a symmetric bilinear form `P` (a multilinear map on two copies of an
abelian group), if `P(3l + m, 3l + m) = 16 P(l, l)` and `P(m, m) = P(l, l)`, then
`P(l, m) = P(l, l)`: indeed `16x = 9x + 6y + x`. -/
theorem bilin_two_trick {G : Type*} [AddCommGroup G]
    (P : MultilinearMap ℤ (fun _ : Fin 2 => G) ℤ)
    (hsymm : ∀ a b, P ![a, b] = P ![b, a]) (l m : G)
    (h16 : P ![l + l + l + m, l + l + l + m] = 16 * P ![l, l])
    (hz : P ![m, m] = P ![l, l]) :
    P ![l, m] = P ![l, l] := by
  have h1 : ∀ a b c : G, P ![a + b, c] = P ![a, c] + P ![b, c] := by
    intro a b c
    have := P.map_update_add ![a, c] 0 a b
    have e : ∀ v : G, Function.update ![a, c] 0 v = ![v, c] := fun v => by
      funext i; fin_cases i <;> simp
    rw [e, e, e] at this
    exact this
  have h2 : ∀ a b c : G, P ![a, b + c] = P ![a, b] + P ![a, c] := by
    intro a b c
    rw [hsymm, h1, hsymm b a, hsymm c a]
  simp only [h1, h2] at h16
  rw [hsymm m l, hz] at h16
  linarith

/-! ### Intersection numbers on a surface as a form on `Pic` -/

section Surface

variable (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p]
  (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞))

/-- The form evaluated on the classes of two invertible modules. -/
theorem picardIntersection_vecTwo (A M : X.Modules)
    [hA : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    [hM : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] :
    picardIntersection k p (𝟙 X) 2 hd
        ![Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf A hA,
          Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf M hM] =
      intersectionNumber k p (𝟙 X) 2 hd ![A, M] := by
  rw [← picardIntersection_picardClass k p (𝟙 X) 2 hd ![A, M]]
  congr 1
  funext q
  fin_cases q <;> rfl

/-- The form is symmetric. -/
theorem picardIntersection_symm
    (a b : Stacks.SheafOfModules.PicardGroup X.presheaf X.ringCatIsSheaf) :
    picardIntersection k p (𝟙 X) 2 hd ![a, b] = picardIntersection k p (𝟙 X) 2 hd ![b, a] := by
  rw [picardIntersection_apply, picardIntersection_apply]
  have h := intersectionNumber_comp_perm k p (𝟙 X) 2 hd (fun q => picardRep (![a, b] q))
    (Equiv.swap 0 1)
  rw [← h]
  apply intersectionNumber_congr_family
  funext q
  fin_cases q <;> rfl

end Surface

/-! ### The fibre degree over the base point is the degree on `X` -/

section FibreBridge

open Stacks.PicardFunctor Stacks.PicardCurve

/-- Vendored from `Stacks.PicardCurve.classFibreRank_eq_finrank` (`CurvePicard/RationalPoints`,
whose `.olean` cannot be built here): the fibre rank of a class over a field is the dimension of
the cohomology of its representative. -/
theorem classFibreRank_eq_finrank' {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsProper f] (L : Stacks.Picard.ofScheme X) (t : Spec (.of k)) (n : ℕ) :
    classFibreRank f L t n = Module.finrank k (cohomologyOverField k f (rep L) n) := by
  obtain rfl : t = (𝟙 (Spec (.of k)) : Spec (.of k) ⟶ Spec (.of k)) (IsLocalRing.closedPoint k) :=
    Subsingleton.elim _ _
  have hφ := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k (Spec (.of k))
    (𝟙 (Spec (.of k)))
  have hsq : IsPullback (𝟙 X) f f (Spec.map (Scheme.descResidueField
      (Scheme.stalkClosedPointTo (𝟙 (Spec (.of k))))) ≫ (Spec (.of k)).fromSpecResidueField
        ((𝟙 (Spec (.of k)) : Spec (.of k) ⟶ Spec (.of k)) (IsLocalRing.closedPoint k))) := by
    rw [hφ]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  exact (Stacks.FibreCohomology.finrank_eq_of_isPullback f (rep L) _ _ (𝟙 X) f hsq (rep L)
    ((Scheme.Modules.pullbackId X).app (rep L)).symm n).symm

/-- The degree of the representative of a class is the degree homomorphism on the class
(vendored from `Stacks.PicardCurve.classDegree_eq`). -/
theorem invertibleCurveDegree_rep_eq (K : Type u) [Field K] {Z : Scheme.{u}}
    (g : Z ⟶ Spec (.of K)) [IsProper g] [IsCurve K g] (hdim : topologicalKrullDim Z ≤ 1)
    (x : Stacks.Picard.ofScheme Z) :
    @invertibleCurveDegree K _ Z g _ hdim (rep x)
        (Stacks.TwoAffineCech.isInvertible_of_isInvertibleModule (rep x)) =
      picardDegree K g hdim (Stacks.GluePicard.picardModelAddEquiv Z.toRingedSpace x) := by
  have h := Stacks.Picard.classOf_picardRepresentative Z.toRingedSpace x
  conv_rhs => rw [← h]
  rw [Stacks.GluePicard.picardModelAddEquiv_classOf]
  exact (picardDegree_classOf K g _ (rep x) _).symm

variable {k : Type u} [Field k] (S : BigFppfSite.{u}) {X : Scheme.{u}} (hX : S.Contains X)
  (hk : S.Contains (Spec (.of k))) (f : S.obj hX ⟶ S.obj hk)
  [IsCurve k (S.inclusion.map f)] [GeometricallyIrreducible (S.inclusion.map f)]
  [Smooth (S.inclusion.map f)] [IsProper (S.inclusion.map f)]
  [IsProjectiveVariety k (S.inclusion.map f)]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ S.inclusion.map f = 𝟙 _)

/-- **Fibre degree over the base point = degree on `X`.** The fibre degree of a class `x` of
`X ×_k Spec k` is the degree of (the representative of) its pullback along
`X ≅ X ×_k Spec k` (vendored form of
`Stacks.PicardFunctor.curveFibreDegree_picardBaseAddEquiv_eq_picardDegree`). -/
theorem curveFibreDegree_baseObj_eq (x : picardAt S hX hk f (baseObj S hk))
    (t : (BigFppfOver.toScheme S (Spec (.of k)) hk).obj (baseObj S hk)) :
    haveI := Stacks.TwoAffineCech.isInvertible_of_isInvertibleModule
      (rep (Stacks.Picard.schemePullbackClass (baseChangeBaseOverIso S hX hk f).hom x))
    curveFibreDegree S hX hk f σ hσ (baseObj S hk) (toPicardFunctorHom S hX hk f _ x) t =
      invertibleCurveDegree k (S.inclusion.map f) (topologicalKrullDim_le_one_of_isCurve S hX hk f)
        (rep (Stacks.Picard.schemePullbackClass (baseChangeBaseOverIso S hX hk f).hom x)) := by
  have hdim := topologicalKrullDim_le_one_of_isCurve S hX hk f
  have hq : IsPullback (baseChangeBaseOverIso S hX hk f).hom (S.inclusion.map f)
      (baseChangeProj S hX hk f (baseObj S hk)) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by
      simp [baseChangeBaseOverIso, pullbackRightIdIso, baseChangeProj]⟩
  have e : ∀ (y : picardAt S hX hk f (baseObj S hk)) (n : ℕ),
      classFibreRank (S.inclusion.map f)
          (Stacks.Picard.schemePullbackClass (baseChangeBaseOverIso S hX hk f).hom y) t n =
        classFibreRank (baseChangeProj S hX hk f (baseObj S hk)) y t n := fun y n =>
    classFibreRank_schemePullbackClass (baseChangeProj S hX hk f (baseObj S hk))
      _ (S.inclusion.map f) (𝟙 _) hq y t n
  have h0 : Stacks.Picard.schemePullbackClass (baseChangeBaseOverIso S hX hk f).hom
      (0 : picardAt S hX hk f (baseObj S hk)) = 0 :=
    map_zero (Stacks.Picard.schemePullbackClassHom _)
  show fibreDegree S hX hk f σ hσ _ _ (toPicardFunctorHom S hX hk f _ x) t = _
  rw [fibreDegree, fibreEuler, fibreEuler, ← map_zero (toPicardFunctorHom S hX hk f (baseObj S hk)),
    fibreRank_toPicardFunctorHom, fibreRank_toPicardFunctorHom, fibreRank_toPicardFunctorHom,
    fibreRank_toPicardFunctorHom, ← e x 0, ← e x 1, ← e 0 0, ← e 0 1, h0,
    classFibreRank_eq_finrank' (S.inclusion.map f), classFibreRank_eq_finrank' (S.inclusion.map f),
    classFibreRank_eq_finrank' (S.inclusion.map f), classFibreRank_eq_finrank' (S.inclusion.map f)]
  haveI := Stacks.TwoAffineCech.isInvertible_of_isInvertibleModule
    (rep (0 : Stacks.Picard.ofScheme X))
  haveI := Stacks.TwoAffineCech.isInvertible_of_isInvertibleModule
    (rep (Stacks.Picard.schemePullbackClass (baseChangeBaseOverIso S hX hk f).hom x))
  have dM := invertibleCurveDegree_eq_sub_of_isZero k (S.inclusion.map f) hdim
    (rep (Stacks.Picard.schemePullbackClass (baseChangeBaseOverIso S hX hk f).hom x))
    (isZero_cohomologyOverField_of_two_le' k (S.inclusion.map f) hdim _)
    (isZero_cohomologyOverField_of_two_le' k (S.inclusion.map f) hdim _)
  have d0 := invertibleCurveDegree_eq_sub_of_isZero k (S.inclusion.map f) hdim
    (rep (0 : Stacks.Picard.ofScheme X))
    (isZero_cohomologyOverField_of_two_le' k (S.inclusion.map f) hdim _)
    (isZero_cohomologyOverField_of_two_le' k (S.inclusion.map f) hdim _)
  have z0 := invertibleCurveDegree_rep_eq k (S.inclusion.map f) hdim 0
  rw [map_zero, map_zero] at z0
  linarith

end FibreBridge


/-! ### G1′: `deg (ι⁻¹)^* L₀ = 2` -/

/-- The degree of an invertible sheaf depends on the structure morphism only through its value. -/
theorem invertibleCurveDegree_congr_structure (k : Type u) [Field k] {X : Scheme.{u}}
    {g g' : X ⟶ Spec (.of k)} (h : g = g') [IsProper g] [IsProper g']
    (hdim : topologicalKrullDim X ≤ 1) (N : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N] :
    invertibleCurveDegree k g hdim N = invertibleCurveDegree k g' hdim N := by
  subst h
  rfl

theorem comp_aux {A Y Z W : Scheme.{u}} (q : A ⟶ Y) (a : Y ⟶ A) (b : A ⟶ Z) (c : Z ⟶ W)
    (h : q ≫ a = 𝟙 A) : q ≫ ((a ≫ b) ≫ c) = b ≫ c := by
  rw [← Category.assoc, ← Category.assoc, h, Category.id_comp]

section Theta

open RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ Stacks.PicardFunctor RamanujanWeil.Arith.TAlb2
  RamanujanWeil.Arith.TAlbR3 RamanujanWeil.Arith.TAlbR2 RamanujanWeil.Arith.TAlbR6
  RamanujanWeil.Arith.TAlbR7

variable {K : Type u} [Field K] [Fintype K]
  {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B] [IsCommMonObj B]
  [AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) B]

/-- The class `pullbackPicardClass φ L` is the class of `(Scheme.Modules.pullback φ).obj L` (the two
pullback functors agree, `Stacks.ProjectiveBundleQuotients.pullbackIso`). -/
theorem pullbackPicardClass_eq_picardClass {X Y : Scheme.{u}} (φ : X ⟶ Y)
    (L : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
    (hL : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L)
    [hP : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 ((Scheme.Modules.pullback φ).obj L)] :
    Stacks.SheafOfModules.pullbackPicardClass φ L hL =
      Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf
        ((Scheme.Modules.pullback φ).obj L) hP :=
  (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2
    ⟨((Stacks.ProjectiveBundleQuotients.pullbackIso φ).app L).symm⟩

/-- **`[-1]^*Θ · Θ = Θ · Θ` (the `[2]`-trick).** On an abelian surface `B`, for every invertible
`L₀`, `(L₀ · [-1]^*L₀) = (L₀ · L₀)`: `[2]^*L₀ ≅ L₀^3 ⊗ [-1]^*L₀` (Stacks 0BFF) and
`([2]^*L₀)² = 16 (L₀)²`, `([-1]^*L₀)² = (L₀)²` (Stacks 0BEX, 0BFG) give
`16x = 9x + 6y + x`. -/
theorem picardIntersection_inv_eq (hB : Stacks.Groupoids.abelianVarietyDimension B = 2)
    (hd : topologicalKrullDim B.left ≤ ((2 : ℕ) : WithBot ℕ∞))
    (L₀ : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
    (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀) :
    picardIntersection (AlgebraicClosure K) B.hom (𝟙 B.left) 2 hd
        ![Stacks.SheafOfModules.picardClass B.left.presheaf B.left.ringCatIsSheaf L₀ hL,
          Stacks.Groupoids.zpowIdPicardClass B L₀ hL (-1)] =
      picardIntersection (AlgebraicClosure K) B.hom (𝟙 B.left) 2 hd
        ![Stacks.SheafOfModules.picardClass B.left.presheaf B.left.ringCatIsSheaf L₀ hL,
          Stacks.SheafOfModules.picardClass B.left.presheaf B.left.ringCatIsSheaf L₀ hL] := by
  haveI : SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 L₀ := hL
  have hBdim : topologicalKrullDim B.left = ((2 : ℕ) : WithBot ℕ∞) := by
    rw [Stacks.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension, hB]
  set P := picardIntersection (AlgebraicClosure K) B.hom (𝟙 B.left) 2 hd with hPdef
  set l := Stacks.SheafOfModules.picardClass B.left.presheaf B.left.ringCatIsSheaf L₀ hL with hl
  set m := Stacks.Groupoids.zpowIdPicardClass B L₀ hL (-1) with hm
  have hx' := picardIntersection_vecTwo (AlgebraicClosure K) B.hom hd L₀ L₀
  have hself : ∀ n : ℤ, n ≠ 0 →
      P ![Stacks.Groupoids.zpowIdPicardClass B L₀ hL n,
          Stacks.Groupoids.zpowIdPicardClass B L₀ hL n] =
        ((n.natAbs ^ (2 * 2) : ℕ) : ℤ) * P ![l, l] := by
    intro n hn
    haveI := Stacks.Groupoids.isFiniteLocallyFreeOfRank_zpow_id (AlgebraicClosure K) B n hn
    haveI := Stacks.Groupoids.surjective_zpow_id (AlgebraicClosure K) B n hn
    haveI hN : SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2
        ((Scheme.Modules.pullback ((𝟙 B : B ⟶ B) ^ n).left).obj L₀) :=
      RamanujanWeil.Arith.TAlbR3.isInvertible_pullback _ L₀
    have h := RamanujanWeil.Arith.TDich4.selfInt_pullback_abelian (AlgebraicClosure K)
      ((𝟙 B : B ⟶ B) ^ n) (n.natAbs ^ (2 * Stacks.Groupoids.abelianVarietyDimension B)) hBdim hd L₀
    rw [hB] at h
    have e1 : Stacks.Groupoids.zpowIdPicardClass B L₀ hL n =
        Stacks.SheafOfModules.picardClass B.left.presheaf B.left.ringCatIsSheaf
          ((Scheme.Modules.pullback ((𝟙 B : B ⟶ B) ^ n).left).obj L₀) hN :=
      (Stacks.Groupoids.zpowIdPicardClass_def B L₀ hL n).trans
        (pullbackPicardClass_eq_picardClass _ L₀ hL)
    rw [e1]
    exact (picardIntersection_vecTwo (AlgebraicClosure K) B.hom hd _ _).trans
      (h.trans (congrArg (fun z => ((n.natAbs ^ (2 * 2) : ℕ) : ℤ) * z) hx'.symm))
  have hcube := Stacks.Groupoids.hasTheoremOfTheCube (AlgebraicClosure K) B
  have ht : Stacks.Groupoids.zpowIdPicardClass B L₀ hL 2 = l + l + l + m := by
    rw [Stacks.Groupoids.zpowIdPicardClass_two B L₀ hL hcube, Stacks.Groupoids.zpowIdPicardClass_one]
  have h16 : P ![l + l + l + m, l + l + l + m] = 16 * P ![l, l] := by
    rw [← ht, hself 2 (by norm_num)]
    norm_num
  have hz : P ![m, m] = P ![l, l] := by
    rw [hm, hself (-1) (by norm_num)]
    norm_num
  exact bilin_two_trick P (picardIntersection_symm (AlgebraicClosure K) B.hom hd) l m h16 hz

variable (T : ThetaCurveGeom B)
  (S : BigFppfSite.{u}) (hX : S.Contains T.X)
  (hk : S.Contains (Spec (.of (AlgebraicClosure K)))) (f : S.obj hX ⟶ S.obj hk)
  (hf : S.inclusion.map f = T.incl ≫ B.hom)
  [IsCurve (AlgebraicClosure K) (S.inclusion.map f)]
  [GeometricallyIrreducible (S.inclusion.map f)] [Smooth (S.inclusion.map f)]
  [IsProper (S.inclusion.map f)] [IsProjectiveVariety (AlgebraicClosure K) (S.inclusion.map f)]

/-- **G1′ (`InvCurveDegreeTwo`) for the theta divisor of an abelian surface.** Let `B` be an
abelian surface over `K̄` and `L₀` an invertible module with a nonzero section `s₀` whose zero
scheme is the theta curve `X` (the A1 data `j`, `hj`). Then `deg (ι⁻¹)^* L₀ = 2`, as the fibre
degree over `Spec K̄` of the class `Q(ι⁻¹)` on `X ×_K̄ Spec K̄`. -/
theorem invCurveDegreeTwo (hB : Stacks.Groupoids.abelianVarietyDimension B = 2)
    (L₀ : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
    (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)
    (s₀ : Γ(L₀, ⊤)) (hs₀ : s₀ ≠ 0)
    (j : T.X ≅ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subscheme)
    (hj : T.incl = j.hom ≫ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subschemeι) :
    InvCurveDegreeTwo T S hX hk f hf L₀ hL := by
  intro t
  haveI : SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 L₀ := hL
  haveI : AlgebraicGeometry.IsIntegral B.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton B.hom
  haveI : AlgebraicGeometry.IsIntegral T.X := T.isCurve.toIsVariety.toIsIntegral
  haveI := T.proper
  have hBdim : topologicalKrullDim B.left = ((2 : ℕ) : WithBot ℕ∞) := by
    rw [Stacks.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension, hB]
  have hXdim : topologicalKrullDim T.X = ((1 : ℕ) : WithBot ℕ∞) := by
    have := T.isCurve
    rw [IsCurve.topologicalKrullDim_eq_one (k := AlgebraicClosure K) (f := T.incl ≫ B.hom)]
    rfl
  haveI hI : SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2
      ((Scheme.Modules.pullback (ι : B ⟶ B).left).obj L₀) :=
    RamanujanWeil.Arith.TAlbR3.isInvertible_pullback _ L₀
  let ψ : T.X ⟶ B.left := T.incl ≫ (ι : B ⟶ B).left
  haveI hψ : SheafOfModules.IsInvertible T.X.presheaf T.X.ringCatSheaf.2
      ((Scheme.Modules.pullback ψ).obj L₀) :=
    RamanujanWeil.Arith.TAlbR3.isInvertible_pullback ψ L₀
  haveI hιI : SheafOfModules.IsInvertible T.X.presheaf T.X.ringCatSheaf.2
      ((Scheme.Modules.pullback T.incl).obj ((Scheme.Modules.pullback (ι : B ⟶ B).left).obj L₀)) :=
    RamanujanWeil.Arith.TAlbR3.isInvertible_pullback T.incl _
  haveI hιL : SheafOfModules.IsInvertible T.X.presheaf T.X.ringCatSheaf.2
      ((Scheme.Modules.pullback T.incl).obj L₀) :=
    RamanujanWeil.Arith.TAlbR3.isInvertible_pullback T.incl L₀
  have hinv : ∀ {Y : Over (Spec (.of (AlgebraicClosure K)))} (g : Y ⟶ B), g⁻¹ = g ≫ ι :=
    fun g => by rw [GrpObj.inv_eq_inv, GrpObj.comp_inv, Category.comp_id]
  have hq1 : (baseChangeBaseOverIso S hX hk f).hom ≫
      (fst (curveOver S hX hk f)
        ((Over.post (X := S.obj hk) S.inclusion).obj (baseObj S hk))).left = 𝟙 _ := by
    have h := (baseChangeBaseOverIso S hX hk f).hom_inv_id
    rw [baseChangeBaseOverIso, CategoryTheory.Limits.pullbackRightIdIso_inv] at h
    exact h
  have hcomp : (baseChangeBaseOverIso S hX hk f).hom ≫
      ((fst (curveOver S hX hk f)
        ((Over.post (X := S.obj hk) S.inclusion).obj (baseObj S hk)) ≫
          inclOver T S hX hk f hf)⁻¹).left = ψ := by
    rw [hinv, Over.comp_left, Over.comp_left]
    exact comp_aux _ _ _ _ hq1
  -- the representative of the pulled-back class is `ψ^* L₀`
  have e : Stacks.PicardCurve.rep (Stacks.Picard.schemePullbackClass (baseChangeBaseOverIso S hX hk f).hom
      (classQ B L₀ hL (Additive.ofMul (fst (curveOver S hX hk f)
        ((Over.post (X := S.obj hk) S.inclusion).obj (baseObj S hk)) ≫
          inclOver T S hX hk f hf)⁻¹))) ≅ (Scheme.Modules.pullback ψ).obj L₀ :=
    (Stacks.PicardCurve.nonempty_rep_schemePullbackClass_iso _ _).some ≪≫
      (Scheme.Modules.pullback _).mapIso
        ((Stacks.PicardCurve.nonempty_rep_picardClass_iso _ _).some ≪≫
          ((Stacks.ProjectiveBundleQuotients.pullbackIso _).app L₀).symm) ≪≫
      (Scheme.Modules.pullbackComp _ _).app L₀ ≪≫ (Scheme.Modules.pullbackCongr hcomp).app L₀
  haveI := Stacks.TwoAffineCech.isInvertible_of_isInvertibleModule
    (Stacks.PicardCurve.rep (Stacks.Picard.schemePullbackClass (baseChangeBaseOverIso S hX hk f).hom
      (classQ B L₀ hL (Additive.ofMul (fst (curveOver S hX hk f)
        ((Over.post (X := S.obj hk) S.inclusion).obj (baseObj S hk)) ≫
          inclOver T S hX hk f hf)⁻¹))))
  have eComp : (Scheme.Modules.pullback ψ).obj L₀ ≅
      (Scheme.Modules.pullback T.incl).obj ((Scheme.Modules.pullback (ι : B ⟶ B).left).obj L₀) :=
    ((Scheme.Modules.pullbackComp T.incl (ι : B ⟶ B).left).app L₀).symm
  have hbI := intersectionNumber_eq_invertibleCurveDegree (AlgebraicClosure K) B.hom hBdim.le L₀
    s₀ hs₀ T.incl j hj hXdim ((Scheme.Modules.pullback (ι : B ⟶ B).left).obj L₀)
  have hbL := intersectionNumber_eq_invertibleCurveDegree (AlgebraicClosure K) B.hom hBdim.le L₀
    s₀ hs₀ T.incl j hj hXdim L₀
  have hm' : Stacks.Groupoids.zpowIdPicardClass B L₀ hL (-1) =
      Stacks.SheafOfModules.picardClass B.left.presheaf B.left.ringCatIsSheaf
        ((Scheme.Modules.pullback (ι : B ⟶ B).left).obj L₀) hI :=
    (Stacks.Groupoids.zpowIdPicardClass_neg_one B L₀ hL).trans
      (pullbackPicardClass_eq_picardClass _ L₀ hL)
  have hA9 := RamanujanWeil.Arith.TAlbR4.ThetaCurveGeom.invertibleCurveDegree_pullback_eq_two T L₀
    hL s₀ hs₀ j hj (by rw [hXdim]; rfl)
  refine (curveFibreDegree_baseObj_eq S hX hk f T.σ (hσf T S hX hk f hf) _ t).trans ?_
  refine (invertibleCurveDegree_congr_structure (AlgebraicClosure K) hf _ _).trans ?_
  refine (invertibleCurveDegree_eq_of_iso (AlgebraicClosure K) (T.incl ≫ B.hom) _ e).trans ?_
  refine (invertibleCurveDegree_eq_of_iso (AlgebraicClosure K) (T.incl ≫ B.hom) _ eComp).trans ?_
  refine hbI.symm.trans ?_
  refine (picardIntersection_vecTwo (AlgebraicClosure K) B.hom hBdim.le _ _).symm.trans ?_
  rw [← hm']
  refine (picardIntersection_inv_eq hB hBdim.le L₀ hL).trans ?_
  refine (picardIntersection_vecTwo (AlgebraicClosure K) B.hom hBdim.le _ _).trans ?_
  exact hbL.trans hA9

end Theta

end RamanujanWeil.Arith.TAlbR9G1
