import RamanujanWeil.Arith.G2FixedModelAlg
import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.CurveModel
import StacksFrontier.AlgebraicGeometry.Variety.Curve.RegularCompactification
import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.FunctionField
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GenericResidueFieldOfSpec

/-!
# The model of `K(x, y)` over `K` (stage 1 of `Genus2FixedModel`)

For `x` transcendental over `K` and `y` quadratic over `K(x)`, with `K` algebraically closed in
`K(x, y)`, the field `K(x)(y)` is the function field of a smooth proper geometrically irreducible
normal curve over a finite (perfect) field `K` (`exists_smooth_model`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order IntermediateField

namespace RamanujanWeil.G2FixedModel

/-- `exists_curve_model`, also recording normality. -/
theorem exists_normal_curve_model (F : Type u) [Field F] (L : Type u) [Field L] [Algebra F L]
    [Algebra.EssFiniteType F L] (htr : Algebra.trdeg F L = 1) :
    ∃ (M : Scheme.{u}) (p : M ⟶ Spec (.of F)) (_ : IsIntegral M) (_ : IsProper p)
      (_ : IsCurve F p) (_ : IsNormal M) (e : L ≃+* M.functionField),
      ∀ c : F, e (algebraMap F L c) = (fieldToStalk p (genericPoint M)).hom c := by
  let K₀ : FinitelyGeneratedFieldExtension F :=
    ⟨CommAlgCat.of F L, ⟨Field.toIsField L, inferInstance⟩⟩
  let V := (functionFieldFunctor F).objPreimage (Opposite.op K₀)
  let i₁ : (functionFieldFunctor F).obj V ≅ Opposite.op K₀ :=
    (functionFieldFunctor F).objObjPreimageIso _
  let e₁ : L ≃ₐ[F] V.toScheme.functionField :=
    CommAlgCat.algEquivOfIso ((ObjectProperty.ι _).mapIso i₁.unop)
  have hV : IsCurve F V.structureMap := by
    rw [isCurve_iff_trdeg_functionField_eq_one]
    exact e₁.trdeg_eq ▸ htr
  let C : Curve F := ⟨V, hV⟩
  let N := (normalProjectiveCurveToCurve F).objPreimage C
  let i₂ : (normalProjectiveCurveToCurve F).obj N ≅ C :=
    (normalProjectiveCurveToCurve F).objObjPreimageIso C
  let i₃ := (functionFieldFunctor F).mapIso ((ObjectProperty.ι _).mapIso i₂)
  let e₂ : V.toScheme.functionField ≃ₐ[F]
      ((normalProjectiveCurveToCurve F).obj N).obj.toScheme.functionField :=
    CommAlgCat.algEquivOfIso ((ObjectProperty.ι _).mapIso i₃.unop)
  let NV := ((normalProjectiveCurveToCurve F).obj N).obj
  have : IsCurve F NV.structureMap := N.property.1
  have : IsProper NV.structureMap :=
    isProper_of_isProjectiveMorphism NV.structureMap N.property.2.1
  have : IsNormal NV.toScheme := N.property.2.2
  refine ⟨NV.toScheme, NV.structureMap, inferInstance, inferInstance, inferInstance,
    inferInstance, (e₁.trans e₂).toRingEquiv, fun c => ?_⟩
  show e₂ (e₁ (algebraMap F L c)) = _
  rw [AlgEquiv.commutes, AlgEquiv.commutes]
  exact Stacks.BombieriStepanov.functionFieldAlgebraMap_eq_fieldToStalk NV c

/-- Separable closure of `K` in a field `K`-isomorphic to `L` is trivial when every element of `L`
algebraic over `K` is in `K`. -/
lemma separableClosure_eq_bot_of_ringEquiv {K L R : Type u} [Field K] [Field L] [Field R]
    [Algebra K L] [Algebra K R] (e : L ≃+* R) (he : ∀ c : K, e (algebraMap K L c) = algebraMap K R c)
    (h : ∀ a : L, IsAlgebraic K a → ∃ c : K, algebraMap K L c = a) :
    separableClosure K R = ⊥ := by
  let e' : L ≃ₐ[K] R := AlgEquiv.ofRingEquiv (f := e) he
  refine eq_bot_iff.2 fun w hw => ?_
  have halg : IsAlgebraic K (e'.symm w) :=
    (IsSeparable.isIntegral ((mem_separableClosure_iff).1 hw)).isAlgebraic.algHom
      e'.symm.toAlgHom
  obtain ⟨c, hc⟩ := h _ halg
  rw [IntermediateField.mem_bot]
  refine ⟨c, ?_⟩
  have := congrArg e' hc
  rwa [AlgEquiv.commutes, AlgEquiv.apply_symm_apply] at this

variable {K F : Type u} [Field K] [Finite K] [Field F] [Algebra K F]

/-- **The smooth model of `K(x)(y)`.** -/
theorem exists_smooth_model {x y a b : F} (hx : Transcendental K x) (ha : a ∈ K⟮x⟯)
    (hb : b ∈ K⟮x⟯) (hrel : y ^ 2 + a * y = b)
    (hK : ∀ z ∈ IntermediateField.adjoin K {x, y}, IsAlgebraic K z →
      z ∈ (⊥ : IntermediateField K F)) :
    ∃ (M : Scheme.{u}) (t : M ⟶ Spec (.of K)) (_ : IsIntegral M) (_ : IsProper t)
      (_ : IsCurve K t) (_ : IsNormal M) (_ : Smooth t) (_ : GeometricallyIrreducible t)
      (e : K⟮x⟯⟮y⟯ ≃+* M.functionField),
      ∀ c : K, e (algebraMap K _ c) = (fieldToStalk t (genericPoint M)).hom c := by
  have := essFiniteType ha hb hrel
  obtain ⟨M, t, hI, hP, hC, hN, e, he⟩ :=
    exists_normal_curve_model K (K⟮x⟯⟮y⟯) (trdeg_eq_one hx ha hb hrel)
  have hloc : IsLocallyNoetherian M := LocallyOfFiniteType.isLocallyNoetherian t
  have hdim := IsCurve.topologicalKrullDim_eq_one (k := K) (f := t)
  have hreg := isRegular_of_isNormal_of_topologicalKrullDim_le_one M hdim.le
  have hsm : Smooth t := smooth_of_isRegular_of_perfectField K t hreg
  refine ⟨M, t, hI, hP, hC, hN, hsm, ?_, e, he⟩
  -- geometric irreducibility via Stacks 054Q
  have htfae := geometricallyIrreducible_tfae_functionField K M t (genericPoint M)
    (genericPoint_spec M)
  refine (htfae.out 1 3).2 ?_
  have : IsIso (M.residue (genericPoint M)) := isIso_residue_genericPoint M
  let r : M.functionField ≃+* M.residueField (genericPoint M) :=
    (asIso (M.residue (genericPoint M))).commRingCatIsoToRingEquiv
  letI : Algebra K (M.residueField (genericPoint M)) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ t.appTop ≫ M.Γevaluation (genericPoint M)).hom.toAlgebra
  refine separableClosure_eq_bot_of_ringEquiv (e.trans r) (fun c => ?_) (fun w hw => ?_)
  · rw [RingEquiv.trans_apply, he]
    rfl
  · have hmem : (w : F) ∈ IntermediateField.adjoin K {x, y} := by
      rw [← adjoin_simple_adjoin_simple]
      exact w.2
    have hwF : IsAlgebraic K (w : F) :=
      hw.algHom ((K⟮x⟯⟮y⟯).restrictScalars K).val
    obtain ⟨c, hc⟩ := (IntermediateField.mem_bot).1 (hK _ hmem hwF)
    exact ⟨c, Subtype.ext hc⟩

end RamanujanWeil.G2FixedModel
