import RamanujanWeil.Arith.TAlb1_A1
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.ShortExact
import StacksFrontier.AlgebraicGeometry.EulerCharAdditivity.Basic
import StacksFrontier.AlgebraicGeometry.EulerCharDirectSum.Basic
import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CurveInputs
import StacksFrontier.AlgebraicGeometry.CurveEulerBridge.Basic
import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleSplitting.KernelRank
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Rank
import StacksFrontier.AlgebraicGeometry.EulerCharTruncation.Basic
import StacksFrontier.AlgebraicGeometry.ConormalSequenceRight.SchemeShortExact
import StacksFrontier.AlgebraicGeometry.GroupScheme.Differentials
import StacksFrontier.AlgebraicGeometry.F6Rank136.SmoothIsNodal
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension
import StacksFrontier.AlgebraicGeometry.ModuleDescent.InvertibleInput

/-!
# TAlbR3 / A9 — adjunction numerics: `deg(incl^*L₀) = 2`

The conormal sequence `0 ⟶ 𝒞 ⟶ i^*Ω_B ⟶ Ω_X ⟶ 0` of the theta curve, with `i^*Ω_B` free,
`𝒞 ≅ (i^*L₀)^∨` and `Ω_X` invertible, gives by rank additivity at a stalk that `Ω_B` has rank
`2`, and by additivity of the Euler characteristic `deg 𝒞 + deg Ω_X = 0`.

This file: the abstract numerics.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace RamanujanWeil.Arith.TAlbR3

/-- **Rank count at a stalk.** In a short exact sequence `0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` of modules on
a scheme with a point, with `ℱ₁`, `ℱ₃` finite locally free of rank one and `ℱ₂` free on an
index type `I` (a priori of any cardinality), `I` has exactly two elements. -/
theorem cardinal_mk_eq_two_of_shortExact {X : Scheme.{u}} (S : ShortComplex X.Modules)
    (hS : S.ShortExact) {I : Type u}
    (e : S.X₂ ≅ _root_.SheafOfModules.free (R := X.ringCatSheaf) I)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} S.X₁ 1]
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} S.X₃ 1] (x : X) :
    Cardinal.mk I = 2 := by
  let S' : ShortComplex X.Modules :=
    ShortComplex.mk (S.f ≫ e.hom) (e.inv ≫ S.g)
      ((Category.assoc _ _ _).trans ((congrArg (S.f ≫ ·) (e.hom_inv_id_assoc S.g)).trans S.zero))
  have hS' : S'.ShortExact :=
    ShortComplex.shortExact_of_iso (S₁ := S) (S₂ := S')
      (ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) (Category.id_comp _)
        ((e.hom_inv_id_assoc S.g).trans (Category.comp_id _).symm)) hS
  have h1 : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} S'.X₁ 1 :=
    inferInstanceAs (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank S.X₁ 1)
  have h3 : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} S'.X₃ 1 :=
    inferInstanceAs (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank S.X₃ 1)
  let R := X.presheaf.stalk x
  let := Stacks.SheafOfModules.FlatShortExact.stalkModule (X := X.toRingedSpace) S'.X₁ x
  let := Stacks.SheafOfModules.FlatShortExact.stalkModule (X := X.toRingedSpace) S'.X₂ x
  let := Stacks.SheafOfModules.FlatShortExact.stalkModule (X := X.toRingedSpace) S'.X₃ x
  have := AlgebraicGeometry.SheafOfModules.free_stalk_of_isFiniteLocallyFreeOfRank S'.X₁ 1 x
  have := AlgebraicGeometry.SheafOfModules.free_stalk_of_isFiniteLocallyFreeOfRank S'.X₃ 1 x
  let q := (_root_.SheafOfModules.free.generatingSections (R := X.ringCatSheaf) I).localGeneratorsData
  obtain ⟨b⟩ := Stacks.StalkFreeBridge.nonempty_stalkLinearEquiv_of_isLocallyFreeData
    (_root_.SheafOfModules.free (R := X.ringCatSheaf) I) q (⊤ : X.Opens) (x := x) trivial
  have : Module.Free (X.presheaf.stalk x)
      (Stacks.SheafOfModules.FlatShortExact.abStalk (X := X.toRingedSpace) S'.X₂ x) :=
    Module.Free.of_equiv b.symm
  have hb : Module.rank (X.presheaf.stalk x)
      (Stacks.SheafOfModules.FlatShortExact.abStalk (X := X.toRingedSpace) S'.X₂ x) =
        Cardinal.mk I := by
    have := commRing_strongRankCondition (X.presheaf.stalk x)
    exact b.rank_eq.trans (by simp <;> rfl)
  have : StrongRankCondition R := commRing_strongRankCondition R
  obtain ⟨f, g, hf, hfg, hg⟩ :=
    Stacks.SheafOfModules.FlatShortExact.stalkShortExact (X := X.toRingedSpace) S' hS' x
  let T : ShortComplex (ModuleCat R) :=
    ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
      ext m
      exact congrFun hfg.comp_eq_zero m)
  have : Mono T.f := (ModuleCat.mono_iff_injective _).2 hf
  have : Epi T.g := (ModuleCat.epi_iff_surjective _).2 hg
  have hT : T.ShortExact := ShortComplex.ShortExact.mk
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).2 hfg)
  have he := ModuleCat.free_shortExact_rank_add hT
  change Module.rank R (Stacks.SheafOfModules.FlatShortExact.abStalk (X := X.toRingedSpace) S'.X₂ x) =
    Module.rank R (Stacks.SheafOfModules.FlatShortExact.abStalk (X := X.toRingedSpace) S'.X₁ x) +
      Module.rank R (Stacks.SheafOfModules.FlatShortExact.abStalk (X := X.toRingedSpace) S'.X₃ x)
    at he
  rw [AlgebraicGeometry.SheafOfModules.rank_stalk_of_isFiniteLocallyFreeOfRank S'.X₁ 1 x,
    AlgebraicGeometry.SheafOfModules.rank_stalk_of_isFiniteLocallyFreeOfRank S'.X₃ 1 x, hb] at he
  rw [he]
  norm_num

/-- A type of cardinality two is equivalent to `WalkingPair`. -/
theorem nonempty_equiv_walkingPair {I : Type u} (hI : Cardinal.mk I = 2) :
    Nonempty (I ≃ WalkingPair) := by
  have h : Cardinal.mk I = Cardinal.mk (ULift.{u} (Fin 2)) := by simp [hI]
  obtain ⟨e⟩ := Cardinal.eq.1 h
  exact ⟨e.trans (Equiv.ulift.trans (finTwoEquiv.trans WalkingPair.equivBool.symm))⟩

/-- A free module on a two-element index type is `𝒪 ⊞ 𝒪`. -/
def freeIsoBiprod {X : Scheme.{u}} {I : Type u} (eW : I ≃ WalkingPair) :
    _root_.SheafOfModules.free (R := X.ringCatSheaf) I ≅
      _root_.SheafOfModules.unit X.ringCatSheaf ⊞ _root_.SheafOfModules.unit X.ringCatSheaf :=
  Sigma.whiskerEquiv (g := pairFunction (_root_.SheafOfModules.unit X.ringCatSheaf)
      (_root_.SheafOfModules.unit X.ringCatSheaf)) eW
      (fun j => eqToIso (by cases eW j <;> rfl)) ≪≫
    (biprod.isoCoprod _ _).symm

variable (k : Type u) [Field k]

/-- **Adjunction numerics.** On a scheme `X` proper of dimension `≤ 1` over a field, with a point,
let `0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` be short exact with `ℱ₁`, `ℱ₃` invertible and `ℱ₂` free (on any
index type). Then `deg ℱ₁ + deg ℱ₃ = 0`: rank additivity forces `ℱ₂ ≅ 𝒪²`, and the Euler
characteristic is additive. -/
theorem invertibleCurveDegree_add_eq_zero_of_shortExact {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (hdim : topologicalKrullDim X ≤ 1)
    (S : ShortComplex X.Modules) (hS : S.ShortExact) {I : Type u}
    (e : S.X₂ ≅ _root_.SheafOfModules.free (R := X.ringCatSheaf) I)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 S.X₁]
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 S.X₃] (x : X) :
    invertibleCurveDegree k f hdim S.X₁ + invertibleCurveDegree k f hdim S.X₃ = 0 := by
  have h1 := Stacks.ProjectiveBundleSplitting.isFiniteLocallyFreeOfRank_one_of_isInvertible
    S.X₁ inferInstance
  have h3 := Stacks.ProjectiveBundleSplitting.isFiniteLocallyFreeOfRank_one_of_isInvertible
    S.X₃ inferInstance
  obtain ⟨eW⟩ := nonempty_equiv_walkingPair (cardinal_mk_eq_two_of_shortExact S hS e x)
  let O : X.Modules := _root_.SheafOfModules.unit X.ringCatSheaf
  let e₂ : S.X₂ ≅ O ⊞ O := e ≪≫ freeIsoBiprod eW
  have hO : O.IsCoherent := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k f
  have hc1 : S.X₁.IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank k f S.X₁ 1
  have hc3 : S.X₃.IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank k f S.X₃ 1
  have hfinO (n : ℕ) : FiniteDimensional k (cohomologyOverField k f O n) :=
    finiteDimensional_cohomologyOverField_of_isProper k f O n
  have hfin2 (n : ℕ) : FiniteDimensional k (cohomologyOverField k f S.X₂ n) := by
    obtain ⟨l⟩ := nonempty_cohomologyOverField_biprod_linearEquiv k f O O n
    have : FiniteDimensional k (cohomologyOverField k f (O ⊞ O) n) :=
      Module.Finite.equiv l.symm
    exact Module.Finite.equiv (cohomologyOverFieldIso k f e₂ n).toLinearEquiv.symm
  have hr2 (n : ℕ) : Module.finrank k (cohomologyOverField k f S.X₂ n) =
      2 * Module.finrank k (cohomologyOverField k f O n) := by
    obtain ⟨l⟩ := nonempty_cohomologyOverField_biprod_linearEquiv k f O O n
    rw [finrank_cohomologyOverField_eq_of_iso k f e₂ n, l.finrank_eq, Module.finrank_prod]
    ring
  have hvan (F : X.Modules) : ∀ n, 2 ≤ n → IsZero (cohomologyOverField k f F n) :=
    fun n hn => isZero_cohomologyOverField_two_le k f hdim F n hn
  have hadd := finsum_alternating_finrank_cohomologyOverField_add_of_shortExact k f hS
    (fun n => finiteDimensional_cohomologyOverField_of_isProper k f S.X₁ n) hfin2
    (fun n => finiteDimensional_cohomologyOverField_of_isProper k f S.X₃ n) 2
    (hvan S.X₁) (hvan S.X₂) (hvan S.X₃)
  rw [finsum_alternating_finrank_cohomologyOverField_eq_sub_of_isZero k f _ (hvan S.X₁),
    finsum_alternating_finrank_cohomologyOverField_eq_sub_of_isZero k f _ (hvan S.X₂),
    finsum_alternating_finrank_cohomologyOverField_eq_sub_of_isZero k f _ (hvan S.X₃),
    hr2 0, hr2 1] at hadd
  unfold invertibleCurveDegree
  rw [finsum_alternating_finrank_cohomologyOverField_eq_sub_of_isZero k f _ (hvan S.X₁),
    finsum_alternating_finrank_cohomologyOverField_eq_sub_of_isZero k f _ (hvan S.X₃),
    finsum_alternating_finrank_cohomologyOverField_eq_sub_of_isZero k f _ (hvan O)]
  push_cast at hadd
  linarith

/-! ### The geometric inputs that are available -/

/-- `Ω_{X/k}` of a smooth curve is invertible. -/
theorem isInvertible_relativeDifferentials {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsCurve k f] [Smooth f] :
    AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentials f) := by
  have := smoothOfRelativeDimension_one_of_isCurve k f
  exact Stacks.ModuleDescent.isInvertible_of_isFiniteLocallyFreeOfRank_one X _
    (Scheme.Hom.isFiniteLocallyFreeOfRank_one_relativeDifferentials f)

open RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

variable {K : Type u} [Field K] [Fintype K]

/-- **The conormal sequence of a theta curve is short exact** (`X` smooth, Stacks 06AA). -/
theorem conormalShortComplex_shortExact_theta {B : Over (Spec (.of (AlgebraicClosure K)))}
    [GrpObj B] (T : ThetaCurveGeom B) [IsImmersion T.incl] :
    (Stacks.ConormalSequenceRight.conormalShortComplex T.incl B.hom).ShortExact :=
  Stacks.ConormalSequenceRight.conormalShortComplex_shortExact T.incl B.hom T.smooth

/-- **`i^*Ω_B` is free** (`Ω_B` of a group scheme over a field is free, Stacks 047I). -/
theorem exists_free_iso_pullback_relativeDifferentials
    {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B] (T : ThetaCurveGeom B) :
    ∃ I : Type u, Nonempty ((Scheme.Modules.pullback T.incl).obj
      (Scheme.Hom.relativeDifferentials B.hom) ≅
        _root_.SheafOfModules.free (R := T.X.ringCatSheaf) I) := by
  have : GrpObj (Over.mk B.hom) := inferInstanceAs (GrpObj B)
  obtain ⟨I, ⟨e⟩⟩ :=
    AlgebraicGeometry.GroupSchemeDifferentials.exists_free_iso_relativeDifferentials_of_field
      (AlgebraicClosure K) B.left B.hom
  exact ⟨I, ⟨(Scheme.Modules.pullback T.incl).mapIso e ≪≫
    Scheme.Modules.pullbackFreeIso T.incl I⟩⟩

end RamanujanWeil.Arith.TAlbR3
