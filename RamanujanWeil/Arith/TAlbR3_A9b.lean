import RamanujanWeil.Arith.TAlbR3_A9
import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClass
import StacksFrontier.AlgebraicGeometry.Conormal.IsoSquare
import StacksFrontier.AlgebraicGeometry.Picard.CurveDegreeHom
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SubmoduleKer
import RamanujanWeil.Arith.TAlbR2_A2

/-!
# TAlbR3 / A9 (part 2) — adjunction: `deg(ι^*L₀) = deg Ω_X`

`𝒞_{X/B} ≅ (ι^*L₀)^∨` (Stacks 0B3P, via Picard classes) together with the numerics of
`TAlbR3_A9` (`deg 𝒞 + deg Ω_X = 0`, from the conormal sequence with `ι^*Ω_B` free).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace RamanujanWeil.Arith.TAlbR3

variable (k : Type u) [Field k]

open RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

variable {K : Type u} [Field K] [Fintype K]

/-! ### The conormal sheaf of `Z(s₀)` and `L₀` -/

open Stacks.RingedSpace (structureIsSheaf)
open RingedSpaceModuleAdjunction

/-- The two conormal sheaves of an immersion (the one of the conormal sequence, built on
`definingIdeal`, and `Stacks.Conormal.conormalSheaf`, built on the categorical kernel) agree. -/
def conormalSheafBridge' {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i] :
    (Stacks.AlgebraicGeometry.RegularIdealSheaf.conormalSheaf i : Z.Modules) ≅
      Stacks.Conormal.conormalSheaf i :=
  (modulePullback i.liftCoborder.toLRSHom.toShHom).mapIso
    (SheafOfModules.Submodule.kerIsoKernel
      (SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom i.liftCoborder.toLRSHom.toShHom)))

/-- For a closed immersion, the conormal sheaf is the pullback of the ideal sheaf along `i`
itself (the coborder open is everything). -/
def conormalSheafIsoClosed {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] :
    Stacks.Conormal.conormalSheaf i ≅
      (modulePullback i.toLRSHom.toShHom).obj
        (Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom) :=
  Stacks.ClosedImmersion.pullbackIdealSheafIso _
    i.coborderRange.ι.toLRSHom.toShHom i.toLRSHom.toShHom
    (show (i.liftCoborder ≫ i.coborderRange.ι).toLRSHom.toShHom = _ by
      rw [Scheme.Hom.liftCoborder_ι]) |>.symm

/-- The ringed-space isomorphism underlying an isomorphism of schemes. -/
def ringedIso {X Y : Scheme.{u}} (e : X ≅ Y) : X.toRingedSpace ≅ Y.toRingedSpace :=
  (Scheme.forgetToLocallyRingedSpace ⋙ LocallyRingedSpace.forgetToSheafedSpace).mapIso e

/-- Conormal sheaf of `e ≫ i` for an isomorphism `e`: the pullback along `e`. -/
def conormalCompIso {Z Z' X : Scheme.{u}} (e : Z ≅ Z') (i : Z' ⟶ X) :
    (modulePullback (e.hom ≫ i).toLRSHom.toShHom).obj
        (Stacks.ClosedImmersion.idealSheaf (e.hom ≫ i).toLRSHom.toShHom) ≅
      (modulePullback e.hom.toLRSHom.toShHom).obj
        ((modulePullback i.toLRSHom.toShHom).obj
          (Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom)) :=
  Stacks.ClosedImmersion.conormalSheafIsoOfSquare (ringedIso e) (Iso.refl _)
    (e.hom ≫ i).toLRSHom.toShHom i.toLRSHom.toShHom (by
      rw [Iso.refl_hom, Category.comp_id]
      rfl)

theorem schemePullbackClass_neg {X Y : Scheme.{u}} (f : X ⟶ Y) (x : Stacks.Picard.ofScheme Y) :
    Stacks.Picard.schemePullbackClass f (-x) = -Stacks.Picard.schemePullbackClass f x :=
  map_neg (Stacks.Picard.schemePullbackClassHom f) x

/-- **The conormal class of `X ≅ D ↪ Y` is minus the class of `L|_X`** when `𝒪(D) ≅ L`
(Stacks 0B3P, `𝒞_{D/Y} = 𝒪_Y(-D)|_D`). -/
theorem picardClass_conormalSheaf_comp {X Y : Scheme.{u}} (D : Y.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor D] (L : Y.Modules)
    (e : Stacks.Divisors.invertibleSheaf' D ≅ L) (j : X ≅ D.subscheme)
    (hC : Stacks.SheafOfModules.IsInvertible X.presheaf (structureIsSheaf X.toRingedSpace)
      (Stacks.Thickenings.immersionConormalSheaf (j.hom ≫ D.subschemeι)))
    (hP : Stacks.SheafOfModules.IsInvertible X.presheaf (structureIsSheaf X.toRingedSpace)
      ((Scheme.Modules.pullback (j.hom ≫ D.subschemeι)).obj L)) :
    Stacks.SheafOfModules.picardClass X.presheaf (structureIsSheaf X.toRingedSpace) _ hC =
      -Stacks.SheafOfModules.picardClass X.presheaf (structureIsSheaf X.toRingedSpace) _ hP := by
  have hN := Stacks.Divisors.isInvertible_immersionConormalSheaf D
  have hjN : Stacks.SheafOfModules.IsInvertible X.presheaf (structureIsSheaf X.toRingedSpace)
      ((modulePullback j.hom.toLRSHom.toShHom).obj
        (Stacks.Thickenings.immersionConormalSheaf D.subschemeι)) :=
    Stacks.RingedSpace.modulePullback_isInvertible_of _ _ hN
  have h1 : Stacks.SheafOfModules.picardClass X.presheaf (structureIsSheaf X.toRingedSpace) _ hC =
      Stacks.SheafOfModules.picardClass X.presheaf (structureIsSheaf X.toRingedSpace) _ hjN :=
    (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2
      ⟨conormalSheafIsoClosed (j.hom ≫ D.subschemeι) ≪≫ conormalCompIso j D.subschemeι ≪≫
        (modulePullback j.hom.toLRSHom.toShHom).mapIso
          (conormalSheafIsoClosed D.subschemeι).symm⟩
  have h2 := Stacks.Picard.pullbackClass_classOf j.hom.toLRSHom.toShHom _ hN
  have h3 := Stacks.Divisors.picardClass_immersionConormalSheaf D
  have h4 := Stacks.Divisors.negativeTwistPicardClass_eq_neg D
  have hI := Stacks.Divisors.isInvertible_invertibleSheaf_picard D
  have hL : Stacks.SheafOfModules.IsInvertible Y.presheaf (structureIsSheaf Y.toRingedSpace) L :=
    Stacks.SheafOfModules.isInvertible_of_iso _ _ e
  have h5 : Stacks.Divisors.picardClass D =
      Stacks.SheafOfModules.picardClass Y.presheaf (structureIsSheaf Y.toRingedSpace) L hL :=
    (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2 ⟨e⟩
  have h6 := Stacks.Picard.pullbackClass_classOf (j.hom ≫ D.subschemeι).toLRSHom.toShHom L hL
  have h7 := Stacks.Picard.schemePullbackClass_comp j.hom D.subschemeι
    (Stacks.SheafOfModules.picardClass Y.presheaf (structureIsSheaf Y.toRingedSpace) L hL)
  set c := Stacks.SheafOfModules.picardClass Y.presheaf (structureIsSheaf Y.toRingedSpace) L hL
  have e1 : Stacks.Picard.schemePullbackClass D.subschemeι (-c) =
      -Stacks.Picard.schemePullbackClass D.subschemeι c := schemePullbackClass_neg _ _
  have e2 : Stacks.Picard.schemePullbackClass j.hom
      (-Stacks.Picard.schemePullbackClass D.subschemeι c) =
      -Stacks.Picard.schemePullbackClass j.hom
        (Stacks.Picard.schemePullbackClass D.subschemeι c) := schemePullbackClass_neg _ _
  calc _ = _ := h1
    _ = _ := h2.symm
    _ = Stacks.Picard.schemePullbackClass j.hom (Stacks.Picard.schemePullbackClass
          D.subschemeι (Stacks.Divisors.negativeTwistPicardClass D)) := by rw [h3]
    _ = Stacks.Picard.schemePullbackClass j.hom
          (Stacks.Picard.schemePullbackClass D.subschemeι (-c)) := by rw [h4, h5]
    _ = -Stacks.Picard.schemePullbackClass (j.hom ≫ D.subschemeι) c := by rw [e1, e2, h7]
    _ = _ := congrArg Neg.neg h6

/-- The conormal sheaf of `X ≅ D ↪ Y` is invertible. -/
theorem isInvertible_conormalSheaf_of_eq {X Y : Scheme.{u}} (D : Y.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor D] (j : X ≅ D.subscheme) (incl : X ⟶ Y)
    (hincl : incl = j.hom ≫ D.subschemeι) [IsImmersion incl] :
    AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Stacks.Conormal.conormalSheaf incl) := by
  subst hincl
  have hN := Stacks.Divisors.isInvertible_immersionConormalSheaf D
  have hjN : Stacks.SheafOfModules.IsInvertible X.presheaf (structureIsSheaf X.toRingedSpace)
      ((modulePullback j.hom.toLRSHom.toShHom).obj
        (Stacks.Thickenings.immersionConormalSheaf D.subschemeι)) :=
    Stacks.RingedSpace.modulePullback_isInvertible_of _ _ hN
  exact Stacks.SheafOfModules.isInvertible_of_iso _ _
    ((conormalSheafIsoClosed (j.hom ≫ D.subschemeι) ≪≫ conormalCompIso j D.subschemeι ≪≫
        (modulePullback j.hom.toLRSHom.toShHom).mapIso
          (conormalSheafIsoClosed D.subschemeι).symm).symm)

/-- **Degree form.** On a proper curve `X ≅ D ↪ Y`, `deg 𝒞_{X/Y} = - deg(L|_X)`. -/
theorem invertibleCurveDegree_conormalSheaf_eq_neg {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (hdim : topologicalKrullDim X ≤ 1)
    (D : Y.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor D] (L : Y.Modules)
    (e : Stacks.Divisors.invertibleSheaf' D ≅ L) (j : X ≅ D.subscheme) (incl : X ⟶ Y)
    (hincl : incl = j.hom ≫ D.subschemeι) [IsImmersion incl]
    [hC : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Stacks.Conormal.conormalSheaf incl)]
    [hP : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      ((Scheme.Modules.pullback incl).obj L)] :
    invertibleCurveDegree k f hdim (Stacks.Conormal.conormalSheaf incl) =
      -invertibleCurveDegree k f hdim ((Scheme.Modules.pullback incl).obj L) := by
  subst hincl
  have h := picardClass_conormalSheaf_comp D L e j hC hP
  have h' := congrArg (invertibleCurveDegreeHom k f hdim) h
  rw [map_neg, invertibleCurveDegreeHom_picardClass] at h'
  exact (invertibleCurveDegreeHom_picardClass k f hdim _ hC).symm.trans h'

/-- Invertibility of `incl^* L` for an invertible `L`. -/
theorem isInvertible_pullback {X Y : Scheme.{u}} (incl : X ⟶ Y) (L : Y.Modules)
    [hL : AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] :
    AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      ((Scheme.Modules.pullback incl).obj L) :=
  Stacks.RingedSpace.modulePullback_isInvertible_of incl.toLRSHom.toShHom L hL

/-- `𝒪(Z(s)) ≅ L` for a nonzero section `s` of an invertible `L` on an integral scheme. -/
theorem exists_invertibleSheaf'_iso_zeroScheme {Y : Scheme.{u}} [IsIntegral Y] (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L] (s : Γ(L, ⊤))
    (hs : s ≠ 0) :
    ∃ _ : Stacks.Divisors.IsEffectiveCartierDivisor (zeroScheme Y L s),
      Nonempty (Stacks.Divisors.invertibleSheaf' (zeroScheme Y L s) ≅ L) := by
  have hE := isEffectiveCartierDivisor_zeroScheme_of_ne_zero L s hs
  refine ⟨hE, ?_⟩
  have hr : IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property
      (Stacks.Divisors.sectionsOfTop L s) :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Y L _).1
      (by rw [Stacks.Divisors.sectionsOfTop_eval_top]; exact hE)
  have e1 := invertibleSheafIsoZeroSchemeOfIsRegularSection L _ hr
  rw [Stacks.Divisors.sectionsOfTop_eval_top] at e1
  exact ⟨e1.symm⟩

/-- **A9, adjunction: `deg(ι^* L₀) = deg Ω_X`.** For a theta curve presented as
`ι = j ≫ (Z(s₀) ↪ B)` with `s₀ ≠ 0` a section of an invertible `L₀` on the abelian variety
`B`, the conormal sequence `0 → (ι^*L₀)^∨ → ι^*Ω_B → Ω_X → 0` (with `ι^*Ω_B` free) gives
`deg(ι^*L₀) = deg Ω_{X/K̄}`. -/
theorem ThetaCurveGeom.invertibleCurveDegree_pullback_eq_relativeDifferentials
    {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) B] (T : ThetaCurveGeom B)
    (L₀ : B.left.Modules) (hL₀ : Stacks.Ample.IsInvertibleModule B.left L₀) (s₀ : Γ(L₀, ⊤))
    (hs₀ : s₀ ≠ 0) (j : T.X ≅ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subscheme)
    (hj : T.incl = j.hom ≫ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subschemeι)
    (hdim : topologicalKrullDim T.X ≤ 1)
    [AlgebraicGeometry.SheafOfModules.IsInvertible T.X.presheaf T.X.ringCatSheaf.2
      ((Scheme.Modules.pullback T.incl).obj L₀)]
    [AlgebraicGeometry.SheafOfModules.IsInvertible T.X.presheaf T.X.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentials (T.incl ≫ B.hom))] :
    haveI := T.proper
    invertibleCurveDegree (AlgebraicClosure K) (T.incl ≫ B.hom) hdim
        ((Scheme.Modules.pullback T.incl).obj L₀) =
      invertibleCurveDegree (AlgebraicClosure K) (T.incl ≫ B.hom) hdim
        (Scheme.Hom.relativeDifferentials (T.incl ≫ B.hom)) := by
  haveI := T.proper
  have : AlgebraicGeometry.SheafOfModules.IsInvertible B.left.sheaf.obj
      B.left.ringCatSheaf.property L₀ := hL₀
  have : IsIntegral B.left := GeometricallyIntegral.isIntegral_of_subsingleton B.hom
  obtain ⟨hE, ⟨e⟩⟩ := exists_invertibleSheaf'_iso_zeroScheme L₀ s₀ hs₀
  have hE' : Stacks.Divisors.IsEffectiveCartierDivisor
      (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀) := hE
  haveI : IsClosedImmersion T.incl := hj ▸ inferInstance
  let S := Stacks.ConormalSequenceRight.conormalShortComplex T.incl B.hom
  have hS : S.ShortExact := conormalShortComplex_shortExact_theta T
  obtain ⟨I, ⟨eI⟩⟩ := exists_free_iso_pullback_relativeDifferentials T
  have hX1 : AlgebraicGeometry.SheafOfModules.IsInvertible T.X.presheaf T.X.ringCatSheaf.2
      (Stacks.Conormal.conormalSheaf T.incl) :=
    isInvertible_conormalSheaf_of_eq _ j T.incl hj
  have hX1' : AlgebraicGeometry.SheafOfModules.IsInvertible T.X.presheaf T.X.ringCatSheaf.2
      S.X₁ :=
    Stacks.SheafOfModules.isInvertible_of_iso _ _ (conormalSheafBridge' T.incl).symm
  have hX3 : AlgebraicGeometry.SheafOfModules.IsInvertible T.X.presheaf T.X.ringCatSheaf.2
      S.X₃ := ‹AlgebraicGeometry.SheafOfModules.IsInvertible T.X.presheaf T.X.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentials (T.incl ≫ B.hom))›
  have h0 := invertibleCurveDegree_add_eq_zero_of_shortExact (AlgebraicClosure K)
    (T.incl ≫ B.hom) hdim S hS eI (T.σ.base (IsLocalRing.closedPoint (AlgebraicClosure K)))
  have h1 : invertibleCurveDegree (AlgebraicClosure K) (T.incl ≫ B.hom) hdim S.X₁ =
      invertibleCurveDegree (AlgebraicClosure K) (T.incl ≫ B.hom) hdim
        (Stacks.Conormal.conormalSheaf T.incl) :=
    invertibleCurveDegree_eq_of_iso _ _ hdim (conormalSheafBridge' T.incl)
  have h2 := invertibleCurveDegree_conormalSheaf_eq_neg (AlgebraicClosure K) (T.incl ≫ B.hom)
    hdim _ L₀ e j T.incl hj
  have h3 : invertibleCurveDegree (AlgebraicClosure K) (T.incl ≫ B.hom) hdim S.X₃ =
      invertibleCurveDegree (AlgebraicClosure K) (T.incl ≫ B.hom) hdim
        (Scheme.Hom.relativeDifferentials (T.incl ≫ B.hom)) := rfl
  linarith

/-- **A9 with the canonical degree.** Combined with `deg Ω_{X/K̄} = 2g − 2` (Stacks 0C1A, which is
`AlgebraicGeometry.invertibleCurveDegree_relativeDifferentials_eq_two_mul_genus_sub_two` in
`StacksFrontier.AlgebraicGeometry.Curves.DifferentialsDegreeGenus`, whose `.olean` is not built in
this tree), `g = 2` gives `deg(ι^*L₀) = 2`. The hypothesis `hΩ` is exactly that library theorem
specialised to `T`. -/
theorem ThetaCurveGeom.invertibleCurveDegree_pullback_eq_two_of_canonicalDegree
    {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) B] (T : ThetaCurveGeom B)
    (L₀ : B.left.Modules) (hL₀ : Stacks.Ample.IsInvertibleModule B.left L₀) (s₀ : Γ(L₀, ⊤))
    (hs₀ : s₀ ≠ 0) (j : T.X ≅ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subscheme)
    (hj : T.incl = j.hom ≫ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subschemeι)
    (hdim : topologicalKrullDim T.X ≤ 1)
    [AlgebraicGeometry.SheafOfModules.IsInvertible T.X.presheaf T.X.ringCatSheaf.2
      ((Scheme.Modules.pullback T.incl).obj L₀)]
    [AlgebraicGeometry.SheafOfModules.IsInvertible T.X.presheaf T.X.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentials (T.incl ≫ B.hom))]
    (hΩ : haveI := T.proper
      invertibleCurveDegree (AlgebraicClosure K) (T.incl ≫ B.hom) hdim
        (Scheme.Hom.relativeDifferentials (T.incl ≫ B.hom)) = 2 * genus (T.incl ≫ B.hom) - 2) :
    haveI := T.proper
    invertibleCurveDegree (AlgebraicClosure K) (T.incl ≫ B.hom) hdim
        ((Scheme.Modules.pullback T.incl).obj L₀) = 2 := by
  rw [ThetaCurveGeom.invertibleCurveDegree_pullback_eq_relativeDifferentials T L₀ hL₀ s₀ hs₀ j hj hdim, hΩ,
    T.genus_eq]
  norm_num

end RamanujanWeil.Arith.TAlbR3
