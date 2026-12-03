import RamanujanWeil.Arith.G2FixedModelBase
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange
import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.Residue

/-!
# Descent of a curve with generators defined over `K` (stage 3 of `Genus2FixedModel`)

Let `X / Ω` (`Ω ⊇ K` algebraically closed, integral over a finite field `K`) be a smooth proper
geometrically irreducible curve, and `x, y` generators of `Ω(X)` with
`y² + h₀(x) y = f₀(x)`, `h₀, f₀ ∈ K[X]`, `x` transcendental, `y ∉ Ω(x)`. Then there is a smooth
proper geometrically irreducible curve `M / K` of the same genus, an isomorphism
`β : X ≅ M_Ω` over `Ω`, and generators `x₀, y₀` of `K(M)` with `(β ≫ pr₁)^♯ x₀ = x`,
`(β ≫ pr₁)^♯ y₀ = y` (`exists_fixed_model`).

`M` is the model of `K(x)(y)` (`exists_smooth_model`; geometrically irreducible because `K` is
algebraically closed in `K(x, y)`, `mem_bot_of_isAlgebraic`), and `β` is `exists_iso_bc` for
`ι : K(M) ≅ K(x)(y) ⊆ Ω(X)`, whose image and `Ω` generate `Ω(X)`.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IntermediateField Polynomial

namespace RamanujanWeil.G2FixedModel

variable {K Ω : Type u} [Field K] [Finite K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
  [Algebra.IsIntegral K Ω]

/-- **Descent of a curve with generators defined over `K`.** -/
theorem exists_fixed_model {X : Scheme.{u}} (s : X ⟶ Spec (.of Ω)) [IsCurve Ω s]
    [GeometricallyIrreducible s] [Smooth s] [IsProper s] (x y : X.functionField)
    (h₀ f₀ : K[X])
    (hrel : letI := Stacks.BombieriStepanov.functionFieldAlgebra s;
      y ^ 2 + aeval x (h₀.map (algebraMap K Ω)) * y = aeval x (f₀.map (algebraMap K Ω)))
    (hx : letI := Stacks.BombieriStepanov.functionFieldAlgebra s; Transcendental Ω x)
    (hy : letI := Stacks.BombieriStepanov.functionFieldAlgebra s; y ∉ Ω⟮x⟯)
    (htop : letI := Stacks.BombieriStepanov.functionFieldAlgebra s;
      IntermediateField.adjoin Ω {x, y} = ⊤) :
    ∃ (M : Scheme.{u}) (t : M ⟶ Spec (.of K)) (_ : IsCurve K t) (_ : Smooth t) (_ : IsProper t)
      (_ : GeometricallyIrreducible t) (β : X ≅ bc t Ω),
      β.hom ≫ bcSnd t Ω = s ∧ genus t = genus s ∧
      ∃ (_ : IsDominant (β.hom ≫ pullback.fst _ _)) (x₀ y₀ : M.functionField),
        (letI := Stacks.BombieriStepanov.functionFieldAlgebra t;
          IntermediateField.adjoin K {x₀, y₀} = ⊤) ∧
        (β.hom ≫ pullback.fst _ _).functionFieldMap x₀ = x ∧
        (β.hom ≫ pullback.fst _ _).functionFieldMap y₀ = y := by
  letI : Algebra Ω X.functionField := Stacks.BombieriStepanov.functionFieldAlgebra s
  letI : Algebra K X.functionField := ((algebraMap Ω X.functionField).comp (algebraMap K Ω)).toAlgebra
  haveI : IsScalarTower K Ω X.functionField := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hX : IsIntegral X := IsCurve.toIsVariety.toIsIntegral (k := Ω) (f := s)
  have hN : IsNormal X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field s)
  -- the relation over `K(x)`
  set a := aeval x h₀
  set b := aeval x f₀
  have ha : a ∈ K⟮x⟯ := IntermediateField.algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ x)
  have hb : b ∈ K⟮x⟯ := IntermediateField.algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ x)
  have hrel' : y ^ 2 + a * y = b := by
    simpa only [a, b, aeval_map_algebraMap] using hrel
  have hxK : Transcendental K x := fun h => hx (h.tower_top Ω)
  have hK := fun z hz halg => mem_bot_of_isAlgebraic K (Ω := Ω) hx hy ha hb hrel' (z := z) hz halg
  obtain ⟨M, t, hMI, hP, hC, hMN, hS, hG, e, he⟩ := exists_smooth_model hxK ha hb hrel' hK
  -- `ι : K(M) → Ω(X)`
  let A := K⟮x⟯⟮y⟯
  let ιr : M.functionField →+* X.functionField :=
    ((K⟮x⟯⟮y⟯).val.toRingHom).comp e.symm.toRingHom
  let ι : M.functionField ⟶ X.functionField := CommRingCat.ofHom ιr
  have hι : ∀ c : K, ι.hom ((fieldToStalk t (genericPoint M)).hom c) =
      (fieldToStalk s (genericPoint X)).hom (algebraMap K Ω c) := by
    intro c
    change ((e.symm ((fieldToStalk t (genericPoint M)).hom c) : A) : X.functionField) = _
    rw [← he, RingEquiv.symm_apply_apply]
    rfl
  have hxA : x ∈ K⟮x⟯⟮y⟯ :=
    IntermediateField.algebraMap_mem (K⟮x⟯⟮y⟯) (⟨x, mem_adjoin_simple_self K x⟩ : K⟮x⟯)
  have hιx : ι.hom (e ⟨x, hxA⟩) = x := by
    change ((e.symm (e _) : A) : X.functionField) = x
    rw [RingEquiv.symm_apply_apply]
  have hιy : ι.hom (e ⟨y, mem_adjoin_simple_self _ y⟩) = y := by
    change ((e.symm (e _) : A) : X.functionField) = y
    rw [RingEquiv.symm_apply_apply]
  -- `ι(K(M))` and `Ω` generate `Ω(X)`
  have hgen : Subfield.closure (Set.range ι.hom ∪
      Set.range (fieldToStalk s (genericPoint X)).hom) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin Ω {x, y} := htop ▸ IntermediateField.mem_top
    set Sc := Subfield.closure (Set.range ι.hom ∪ Set.range (fieldToStalk s (genericPoint X)).hom)
    have hHF : Set.range (algebraMap Ω X.functionField) ⊆ Sc := by
      rintro _ ⟨c, rfl⟩
      exact Subfield.subset_closure (Or.inr ⟨c, rfl⟩)
    have hHS : ({x, y} : Set X.functionField) ⊆ Sc := by
      rintro w (rfl | rfl)
      · exact Subfield.subset_closure (Or.inl ⟨_, hιx⟩)
      · exact Subfield.subset_closure (Or.inl ⟨_, hιy⟩)
    exact (IntermediateField.adjoin_le_subfield (F := Ω) (S := {x, y}) (K := Sc) hHF hHS) hz
  obtain ⟨β, hβs, hdom, hffm⟩ := exists_iso_bc (t := t) (s := s) ι hι hgen
  -- the genus
  have hg1 : genus t = genus (bcSnd t Ω) :=
    (genus_baseChange K Ω (pullback.fst _ _) (bcSnd t Ω) t (IsPullback.of_hasPullback _ _)).symm
  have hid : Spec.map (CommRingCat.ofHom (algebraMap Ω Ω)) = 𝟙 _ := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap Ω Ω))) := by rw [hid]; infer_instance
  have hg2 : genus s = genus (bcSnd t Ω) := by
    refine genus_baseChange Ω Ω β.hom s (bcSnd t Ω) (IsPullback.of_horiz_isIso ⟨?_⟩)
    rw [hβs, hid, Category.comp_id]
  -- generators
  letI : Algebra K M.functionField := Stacks.BombieriStepanov.functionFieldAlgebra t
  let e' : A ≃ₐ[K] M.functionField := AlgEquiv.ofRingEquiv (f := e) he
  have hgenA : IntermediateField.adjoin K {(⟨x, hxA⟩ : A), ⟨y, mem_adjoin_simple_self _ y⟩} = ⊤ := by
    rw [eq_top_iff]
    intro a _
    have ha : (a : X.functionField) ∈ IntermediateField.adjoin K {x, y} := by
      rw [← adjoin_simple_adjoin_simple]
      exact a.2
    let valK : A →ₐ[K] X.functionField :=
      { (K⟮x⟯⟮y⟯).val.toRingHom with commutes' := fun _ => rfl }
    have hpair : ({x, y} : Set X.functionField) =
        valK '' {(⟨x, hxA⟩ : A), ⟨y, mem_adjoin_simple_self _ y⟩} := by
      rw [Set.image_pair]; rfl
    rw [hpair, ← IntermediateField.adjoin_map] at ha
    obtain ⟨b, hb, hba⟩ := ha
    rwa [show b = a from Subtype.ext hba] at hb
  refine ⟨M, t, hC, hS, hP, hG, β, hβs, hg1.trans hg2.symm, hdom, e ⟨x, hxA⟩,
    e ⟨y, mem_adjoin_simple_self _ y⟩, ?_, ?_, ?_⟩
  · have := congrArg (IntermediateField.map e'.toAlgHom) hgenA
    rw [IntermediateField.adjoin_map, Set.image_pair, ← AlgHom.fieldRange_eq_map] at this
    exact this.trans ((AlgHom.fieldRange_eq_top).2 e'.surjective)
  · rw [hffm]
    exact hιx
  · rw [hffm]
    exact hιy

end RamanujanWeil.G2FixedModel
