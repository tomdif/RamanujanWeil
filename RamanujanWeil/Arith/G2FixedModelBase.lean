import RamanujanWeil.Arith.G2FixedModelCurve
import StacksFrontier.AlgebraicGeometry.Curves.RationalMapExtension
import StacksFrontier.AlgebraicGeometry.Curves.InseparableFactorizationChain
import StacksFrontier.AlgebraicGeometry.Picard.BaseChangeCurveTorsionFinite
import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.ValuationCenter
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular
import StacksFrontier.AlgebraicGeometry.Morphisms.DimensionFormula.FunctionField
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PointCountMonotone

/-!
# The morphism `X → M_Ω` (stage 2 of `Genus2FixedModel`)

Let `M / K` be a smooth proper geometrically irreducible curve, `X / Ω` a normal proper curve, and
`ι : K(M) → K(X)` a field map compatible with `K → Ω`. The morphism
`Spec K(X) → M_Ω = M ×_K Ω`, given by `ι` on the first factor and the structure map on the second
(`genericMap`), spreads out to a rational map over `Ω` (Mathlib's `RationalMap.ofFunctionField`),
hence (Stacks 0BXZ, `toRationalMap_bijective`) to a morphism `φ : X → M_Ω` over `Ω` with
`X.fromSpecStalk η ≫ φ = genericMap` (`exists_hom_generic`).
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IntermediateField

namespace RamanujanWeil.G2FixedModel

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
  {M : Scheme.{u}} (t : M ⟶ Spec (.of K)) [IsIntegral M]
  {X : Scheme.{u}} (s : X ⟶ Spec (.of Ω)) [IsIntegral X]

/-- The base change `M_Ω`. -/
noncomputable abbrev bc (Ω : Type u) [Field Ω] [Algebra K Ω] : Scheme.{u} :=
  pullback t (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))

/-- Its structure map over `Ω`. -/
noncomputable abbrev bcSnd (Ω : Type u) [Field Ω] [Algebra K Ω] : bc t Ω ⟶ Spec (.of Ω) :=
  pullback.snd t (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))

variable {t s}

/-- The morphism `Spec K(X) → M_Ω`. -/
noncomputable def genericMap (ι : M.functionField ⟶ X.functionField)
    (hι : ∀ c : K, ι.hom ((fieldToStalk t (genericPoint M)).hom c) =
      (fieldToStalk s (genericPoint X)).hom (algebraMap K Ω c)) :
    Spec X.functionField ⟶ bc t Ω :=
  pullback.lift (Spec.map ι ≫ M.fromSpecStalk (genericPoint M))
    (Spec.map (fieldToStalk s (genericPoint X))) (by
      rw [Category.assoc, Stacks.BombieriStepanov.fromSpecStalk_comp_eq_specMap_fieldToStalk,
        ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext c
      exact hι c)

lemma genericMap_fst (ι : M.functionField ⟶ X.functionField) (hι) :
    genericMap (t := t) (s := s) ι hι ≫ pullback.fst _ _ =
      Spec.map ι ≫ M.fromSpecStalk (genericPoint M) :=
  pullback.lift_fst _ _ _

lemma genericMap_snd (ι : M.functionField ⟶ X.functionField) (hι) :
    genericMap (t := t) (s := s) ι hι ≫ bcSnd t Ω = X.fromSpecStalk (genericPoint X) ≫ s := by
  rw [Stacks.BombieriStepanov.fromSpecStalk_comp_eq_specMap_fieldToStalk]
  exact pullback.lift_snd _ _ _

variable (t) in
instance isCurve_bcSnd [IsCurve K t] [Smooth t] [GeometricallyIrreducible t] :
    IsCurve Ω (bcSnd t Ω) := by
  have : IsCurve K (Over.mk t).hom := ‹IsCurve K t›
  have : Smooth (Over.mk t).hom := ‹Smooth t›
  have : GeometricallyIrreducible (Over.mk t).hom := ‹GeometricallyIrreducible t›
  exact Stacks.Picard.isCurve_baseChange_of_geometricallyIrreducible (Over.mk t) Ω

/-- **The morphism `X → M_Ω` extending `genericMap`.** -/
theorem exists_hom_generic [IsCurve K t] [Smooth t] [GeometricallyIrreducible t] [IsProper t]
    [IsCurve Ω s] [IsNormal X] (ι : M.functionField ⟶ X.functionField) (hι) :
    ∃ φ : X ⟶ bc t Ω, φ ≫ bcSnd t Ω = s ∧
      X.fromSpecStalk (genericPoint X) ≫ φ = genericMap (t := t) (s := s) ι hι := by
  have : IsProperVariety Ω (bcSnd t Ω) := { }
  let γ := genericMap (t := t) (s := s) ι hι
  let ρ := Scheme.RationalMap.ofFunctionField s (bcSnd t Ω) γ (genericMap_snd ι hι)
  have hρ := (Scheme.RationalMap.equivFunctionField s (bcSnd t Ω) ⟨γ, genericMap_snd ι hι⟩).2
  letI : X.Over (Spec (.of Ω)) := ⟨s⟩
  letI : (bc t Ω).Over (Spec (.of Ω)) := ⟨bcSnd t Ω⟩
  have hover : ρ.IsOver (Spec (.of Ω)) := Scheme.RationalMap.isOver_iff.2 hρ
  have : IsCurve Ω (Over.mk s).hom := ‹IsCurve Ω s›
  have : IsNormal (Over.mk s).left := ‹IsNormal X›
  have : IsProperVariety Ω (Over.mk (bcSnd t Ω)).hom := ‹IsProperVariety Ω (bcSnd t Ω)›
  obtain ⟨φ, hφ⟩ := (toRationalMap_bijective Ω (Over.mk s) (Over.mk (bcSnd t Ω))).2 ⟨ρ, hover⟩
  have hφ' : φ.left.toRationalMap = ρ := congrArg Subtype.val hφ
  refine ⟨φ.left, Over.w φ, ?_⟩
  have h := congrArg Scheme.RationalMap.fromFunctionField hφ'
  rw [Scheme.RationalMap.fromFunctionField_ofFunctionField] at h
  refine Eq.trans ?_ h
  simp [Scheme.Hom.toRationalMap, Scheme.RationalMap.fromFunctionField_toRationalMap]

/-! ### Dominance and the isomorphism -/

/-- A morphism of integral schemes sending the generic point to the generic point is dominant. -/
lemma isDominant_of_genericPoint {A B : Scheme.{u}} [IsIntegral A] [IsIntegral B] (f : A ⟶ B)
    (h : f (genericPoint A) = genericPoint B) : IsDominant f := by
  refine ⟨?_⟩
  rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro b
  have hb : b ∈ closure ({genericPoint B} : Set B) := by
    rw [(genericPoint_spec B).def]; trivial
  exact closure_mono (Set.singleton_subset_iff.2 (h ▸ Set.mem_range_self _)) hb

/-- The generic point of a curve is not closed. -/
lemma not_isClosed_genericPoint {k : Type u} [Field k] {A : Scheme.{u}} (f : A ⟶ Spec (.of k))
    [IsCurve k f] : ¬ IsClosed ({genericPoint A} : Set A) := by
  intro hcl
  have huniv : ({genericPoint A} : Set A) = Set.univ := by
    rw [← hcl.closure_eq, (genericPoint_spec A).def]
  have hinf := Stacks.EtaleCohomology.infinite_closedPoints_of_isCurve (f := f)
  apply hinf
  refine Set.Subsingleton.finite fun a _ b _ => ?_
  have ha : a ∈ ({genericPoint A} : Set A) := huniv ▸ Set.mem_univ a
  have hb : b ∈ ({genericPoint A} : Set A) := huniv ▸ Set.mem_univ b
  rw [Set.mem_singleton_iff] at ha hb
  rw [ha, hb]

/-- The functions of `Scheme.Hom.functionFieldMap` and Stacks' `functionFieldMap` agree. -/
lemma hom_functionFieldMap_eq {A B : Scheme.{u}} [IsIntegral A] [IsIntegral B] (f : A ⟶ B)
    [IsDominant f] : (Scheme.Hom.functionFieldMap f).hom = functionFieldMap f := by
  suffices h : Scheme.Hom.functionFieldMap f = CommRingCat.ofHom (functionFieldMap f) by
    rw [h]; rfl
  apply Spec.map_injective
  apply (cancel_mono (B.fromSpecStalk (genericPoint B))).mp
  rw [functionFieldMap_fromSpecStalk, Scheme.Hom.functionFieldMap, Spec.map_comp, Category.assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

section Iso

variable [IsCurve K t] [Smooth t] [GeometricallyIrreducible t] [IsProper t]
  [IsCurve Ω s] [IsNormal X] [IsProper s] [Algebra.IsIntegral K Ω]

/-- The only point of `M_Ω` over the generic point of `M` is the generic point. -/
lemma eq_genericPoint_of_fst (z : bc t Ω) (hz : pullback.fst t _ z = genericPoint M) :
    z = genericPoint (bc t Ω) := by
  by_contra hne
  have hdim := IsCurve.topologicalKrullDim_eq_one (k := Ω) (f := bcSnd t Ω)
  have hcl := Stacks.AlgebraicGeometry.AmpleDimensionOne.isClosed_singleton_of_ne_genericPoint
    (bc t Ω) hdim hne
  have : IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) :=
    IsIntegralHom.SpecMap_iff.2 (algebraMap_isIntegral_iff.2 inferInstance)
  have hc := (pullback.fst t (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).isClosedMap _ hcl
  rw [Set.image_singleton, hz] at hc
  exact not_isClosed_genericPoint t hc

variable (ι : M.functionField ⟶ X.functionField) (hι : ∀ c : K,
  ι.hom ((fieldToStalk t (genericPoint M)).hom c) =
    (fieldToStalk s (genericPoint X)).hom (algebraMap K Ω c))

include hι in
/-- **`X ≅ M_Ω`** when `ι(K(M))` and `Ω` generate `K(X)`. -/
theorem exists_iso_bc
    (hgen : Subfield.closure (Set.range ι.hom ∪ Set.range (fieldToStalk s (genericPoint X)).hom)
      = ⊤) :
    ∃ β : X ≅ bc t Ω, β.hom ≫ bcSnd t Ω = s ∧
      ∃ _ : IsDominant (β.hom ≫ pullback.fst _ _),
        Scheme.Hom.functionFieldMap (β.hom ≫ pullback.fst _ _) = ι := by
  obtain ⟨φ, hφs, hφg⟩ := exists_hom_generic (t := t) (s := s) ι hι
  -- the generic point
  have hpt : φ (genericPoint X) = genericPoint (bc t Ω) := by
    refine eq_genericPoint_of_fst _ ?_
    have h1 : (X.fromSpecStalk (genericPoint X) ≫ φ ≫ pullback.fst _ _)
        (IsLocalRing.closedPoint _) = pullback.fst t _ (φ (genericPoint X)) := by
      change (pullback.fst t (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).base (φ.base (X.fromSpecStalk (genericPoint X) (IsLocalRing.closedPoint _))) = _
      rw [Scheme.fromSpecStalk_closedPoint]
    rw [← h1, reassoc_of% hφg, genericMap_fst]
    change M.fromSpecStalk _ ((Spec.map ι) (IsLocalRing.closedPoint _)) = _
    rw [Subsingleton.elim ((Spec.map ι) (IsLocalRing.closedPoint _))
      (IsLocalRing.closedPoint (M.presheaf.stalk (genericPoint M))),
      Scheme.fromSpecStalk_closedPoint]
  have : IsDominant φ := isDominant_of_genericPoint φ hpt
  have hfstpt : pullback.fst t (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
      (genericPoint (bc t Ω)) = genericPoint M := by
    rw [← hpt]
    have h1 : (X.fromSpecStalk (genericPoint X) ≫ φ ≫ pullback.fst _ _)
        (IsLocalRing.closedPoint _) = pullback.fst t _ (φ (genericPoint X)) := by
      change (pullback.fst t (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).base (φ.base (X.fromSpecStalk (genericPoint X) (IsLocalRing.closedPoint _))) = _
      rw [Scheme.fromSpecStalk_closedPoint]
    rw [← h1, reassoc_of% hφg, genericMap_fst]
    change M.fromSpecStalk _ ((Spec.map ι) (IsLocalRing.closedPoint _)) = _
    rw [Subsingleton.elim ((Spec.map ι) (IsLocalRing.closedPoint _))
      (IsLocalRing.closedPoint (M.presheaf.stalk (genericPoint M))),
      Scheme.fromSpecStalk_closedPoint]
  have : IsDominant (pullback.fst t (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))) :=
    isDominant_of_genericPoint _ hfstpt
  -- the function field map of `φ ≫ fst` is `ι`
  have hι' : functionFieldMap (φ ≫ pullback.fst _ _) = ι.hom := by
    suffices h : CommRingCat.ofHom (functionFieldMap (φ ≫ pullback.fst t
        (Spec.map (CommRingCat.ofHom (algebraMap K Ω))))) = ι by rw [← h]; rfl
    apply Spec.map_injective
    apply (cancel_mono (M.fromSpecStalk (genericPoint M))).mp
    rw [functionFieldMap_fromSpecStalk, reassoc_of% hφg, genericMap_fst]
  -- `φ^♯` is surjective
  set fst := pullback.fst t (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
  have hcomp := functionFieldMap_comp φ fst
  let VX : Variety Ω := ⟨X, s⟩
  let VB : Variety Ω := ⟨bc t Ω, bcSnd t Ω⟩
  let g : Over.mk VX.structureMap ⟶ Over.mk VB.structureMap := Over.homMk φ hφs
  have : IsDominant g.left := ‹IsDominant φ›
  have hΩ : ∀ c : Ω, functionFieldMap φ ((fieldToStalk (bcSnd t Ω) (genericPoint _)).hom c) =
      (fieldToStalk s (genericPoint X)).hom c := by
    intro c
    have h := functionFieldMap_algebraMap VX VB g c
    rw [← Stacks.BombieriStepanov.functionFieldAlgebraMap_eq_fieldToStalk VB,
      ← Stacks.BombieriStepanov.functionFieldAlgebraMap_eq_fieldToStalk VX]
    exact h
  have hsurj : Function.Surjective (functionFieldMap φ) := by
    have hle : Subfield.closure (Set.range ι.hom ∪ Set.range (fieldToStalk s (genericPoint X)).hom)
        ≤ (functionFieldMap φ).fieldRange := by
      rw [Subfield.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · exact ⟨functionFieldMap fst a, by rw [← RingHom.comp_apply, ← hcomp, hι']⟩
      · exact ⟨_, hΩ c⟩
    rw [hgen, top_le_iff] at hle
    intro z
    have hz : z ∈ (functionFieldMap φ).fieldRange := hle ▸ Subfield.mem_top z
    exact hz
  have hbij : Function.Bijective (functionFieldMap g.left) :=
    ⟨(functionFieldMap φ).injective, hsurj⟩
  have : IsNormal (bc t Ω) := isNormal_of_isRegular _ (isRegular_of_smooth_over_field (bcSnd t Ω))
  have : IsCurve Ω VX.structureMap := ‹IsCurve Ω s›
  have : IsNormal VX.toScheme := ‹IsNormal X›
  have : IsProper VX.structureMap := ‹IsProper s›
  have : IsCurve Ω VB.structureMap := isCurve_bcSnd t
  have : IsNormal VB.toScheme := ‹IsNormal (bc t Ω)›
  have : IsProper VB.structureMap := (inferInstance : IsProper (bcSnd t Ω))
  have hiso : IsIso g := isIso_of_bijective_functionFieldMap VX VB g hbij
  have : IsIso φ := inferInstanceAs (IsIso ((Over.forget _).map g))
  refine ⟨asIso φ, hφs, ?_⟩
  have hdom : IsDominant ((asIso φ).hom ≫ fst) := by
    refine isDominant_of_genericPoint _ ?_
    change fst (φ (genericPoint X)) = _
    rw [hpt, hfstpt]
  refine ⟨hdom, ?_⟩
  apply CommRingCat.hom_ext
  rw [hom_functionFieldMap_eq]
  exact hι'

end Iso

end RamanujanWeil.G2FixedModel

#print axioms RamanujanWeil.G2FixedModel.exists_iso_bc
