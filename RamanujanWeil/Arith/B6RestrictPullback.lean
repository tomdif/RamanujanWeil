import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Adjunction.CompositionIso

/-!
# Restriction vs. pullback along composites of open immersions (bridge B6, coherence)

`restrictFunctorIsoPullback (f ≫ g)` is the composite of `restrictFunctorComp`, the two
`restrictFunctorIsoPullback`, and `pullbackComp` (`restrictFunctorIsoPullback_comp`).

Both sides are isomorphisms between left adjoints of `pushforward (f ≫ g)`; they agree after
transport along the restriction adjunction, where both become the unit of the pullback
adjunction.
-/

universe u

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g]

/-- An isomorphism between two left adjoints of the same functor is `leftAdjointUniq` as soon as it
carries the first unit to the second. -/
lemma eq_leftAdjointUniq {C D : Type*} [Category C] [Category D] {F F' : C ⥤ D} {G : D ⥤ C}
    (adj1 : F ⊣ G) (adj2 : F' ⊣ G) (θ : F ⟶ F')
    (h : adj1.unit ≫ Functor.whiskerRight θ G = adj2.unit) :
    θ = (Adjunction.leftAdjointUniq adj1 adj2).hom := by
  ext x
  apply (adj1.homEquiv _ _).injective
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_unit]
  exact congrArg (fun t => t.app x) h

/-- `leftAdjointUniq` of composite adjunctions is the horizontal composite. -/
lemma leftAdjointUniq_comp {C D E : Type*} [Category C] [Category D] [Category E]
    {F₁ F₁' : C ⥤ D} {G₁ : D ⥤ C} {F₂ F₂' : D ⥤ E} {G₂ : E ⥤ D}
    (a1 : F₁ ⊣ G₁) (a1' : F₁' ⊣ G₁) (a2 : F₂ ⊣ G₂) (a2' : F₂' ⊣ G₂) :
    (Adjunction.leftAdjointUniq (a1.comp a2) (a1'.comp a2')).hom =
      Functor.whiskerRight (Adjunction.leftAdjointUniq a1 a1').hom F₂ ≫
        Functor.whiskerLeft F₁' (Adjunction.leftAdjointUniq a2 a2').hom := by
  symm
  apply eq_leftAdjointUniq
  ext x
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Adjunction.comp_unit_app, Functor.comp_map, Functor.map_comp, Category.assoc]
  have n := a2.unit.naturality ((a1.leftAdjointUniq a1').hom.app x)
  simp only [Functor.id_map, Functor.comp_map] at n
  rw [← G₁.map_comp, ← G₁.map_comp, ← Category.assoc (a2.unit.app _), ← n, Category.assoc,
    Adjunction.unit_leftAdjointUniq_hom_app, G₁.map_comp, ← Category.assoc,
    Adjunction.unit_leftAdjointUniq_hom_app]

/-- `leftAdjointCompIso` is natural in the adjunctions, through `leftAdjointUniq`. -/
lemma leftAdjointCompIso_naturality {C₀ C₁ C₂ : Type*} [Category C₀] [Category C₁] [Category C₂]
    {F₀₁ F₀₁' : C₀ ⥤ C₁} {F₁₂ F₁₂' : C₁ ⥤ C₂} {F₀₂ F₀₂' : C₀ ⥤ C₂}
    {G₁₀ : C₁ ⥤ C₀} {G₂₁ : C₂ ⥤ C₁} {G₂₀ : C₂ ⥤ C₀}
    (A₀₁ : F₀₁ ⊣ G₁₀) (A₁₂ : F₁₂ ⊣ G₂₁) (A₀₂ : F₀₂ ⊣ G₂₀)
    (B₀₁ : F₀₁' ⊣ G₁₀) (B₁₂ : F₁₂' ⊣ G₂₁) (B₀₂ : F₀₂' ⊣ G₂₀) (e : G₂₁ ⋙ G₁₀ ≅ G₂₀) :
    (Adjunction.leftAdjointCompIso A₀₁ A₁₂ A₀₂ e).inv ≫
        (Adjunction.leftAdjointUniq (A₀₁.comp A₁₂) (B₀₁.comp B₁₂)).hom ≫
          (Adjunction.leftAdjointCompIso B₀₁ B₁₂ B₀₂ e).hom =
      (Adjunction.leftAdjointUniq A₀₂ B₀₂).hom := by
  apply eq_leftAdjointUniq
  ext x
  simp [Adjunction.leftAdjointCompIso_hom_app, Adjunction.leftAdjointCompIso_inv_app]
  set U := (A₀₁.comp A₁₂).leftAdjointUniq (B₀₁.comp B₁₂)
  set y := F₀₂'.obj x
  -- move `e.hom` to the right
  have n1 := e.hom.naturality (U.hom.app x)
  have n2 := e.hom.naturality (F₁₂'.map (F₀₁'.map (B₀₂.unit.app x)))
  have n3 := e.hom.naturality (F₁₂'.map (F₀₁'.map (e.inv.app y)))
  have n4 := e.hom.naturality (F₁₂'.map (B₀₁.counit.app (G₂₁.obj y)))
  have n5 := e.hom.naturality (B₁₂.counit.app y)
  simp only [Functor.comp_map] at n1 n2 n3 n4 n5
  rw [← reassoc_of% n1, ← reassoc_of% n2, ← reassoc_of% n3, ← reassoc_of% n4]
  erw [← n5]
  -- the composite unit of `A`, then of `B`
  have hU := Adjunction.unit_leftAdjointUniq_hom_app (A₀₁.comp A₁₂) (B₀₁.comp B₁₂) x
  simp only [Adjunction.comp_unit_app, Functor.comp_map, Functor.map_comp, Category.assoc] at hU
  rw [reassoc_of% hU]
  have m1 := (B₀₁.comp B₁₂).unit.naturality (B₀₂.unit.app x)
  have m2 := (B₀₁.comp B₁₂).unit.naturality (e.inv.app y)
  simp only [Adjunction.comp_unit_app, Functor.comp_map, Functor.id_map, Functor.map_comp,
    Category.assoc] at m1 m2
  rw [← reassoc_of% m1, ← reassoc_of% m2]
  have t := (B₀₁.comp B₁₂).right_triangle_components y
  simp only [Adjunction.comp_unit_app, Adjunction.comp_counit_app, Functor.comp_map,
    Functor.comp_obj, Functor.map_comp, Category.assoc] at t
  rw [reassoc_of% t]
  simp only [Functor.id_obj, Iso.inv_hom_id_app]
  exact Category.comp_id _

lemma presheaf_map_four {T : TopCat.{u}} {D : Type*} [Category D] (P : (TopologicalSpace.Opens T)ᵒᵖ ⥤ D)
    {A B C' D' : (TopologicalSpace.Opens T)ᵒᵖ} (a : A ⟶ B) (b : B ⟶ C') (c : C' ⟶ D') (d : D' ⟶ A) :
    P.map a ≫ P.map b ≫ P.map c ≫ P.map d = P.map (𝟙 A) := by
  rw [← P.map_comp, ← P.map_comp, ← P.map_comp]
  congr 1

/-- `restrictFunctorComp` is the composition isomorphism of the restriction adjunctions. -/
lemma restrictFunctorComp_inv_eq :
    (restrictFunctorComp f g).inv =
      (Adjunction.leftAdjointCompIso (restrictAdjunction g) (restrictAdjunction f)
        (restrictAdjunction (f ≫ g)) (pushforwardComp f g)).hom := by
  rw [Adjunction.leftAdjointCompIso_hom]
  apply (conjugateEquiv (restrictAdjunction (f ≫ g))
    ((restrictAdjunction g).comp (restrictAdjunction f))).injective
  rw [Adjunction.leftAdjointCompNatTrans, Equiv.apply_symm_apply]
  ext M U : 3
  simp [conjugateEquiv_apply_app]
  simp only [restrict_map, pushforward_obj_presheaf_map]
  convert M.presheaf.map_id
    (Opposite.op ((TopologicalSpace.Opens.map (f ≫ g).base).obj U)) using 2
  all_goals first | rfl | skip
  apply heq_of_eq
  exact presheaf_map_four M.presheaf _ _ _ _

/-- **Restriction vs. pullback along a composite.** The comparison
`restrictFunctorIsoPullback (f ≫ g)` factors through the composition isomorphism of the
restriction adjunctions, the two comparisons, and `pullbackComp`. -/
lemma restrictFunctorIsoPullback_comp :
    (restrictFunctorIsoPullback (f ≫ g)).hom =
      (Adjunction.leftAdjointCompIso (restrictAdjunction g) (restrictAdjunction f)
          (restrictAdjunction (f ≫ g)) (pushforwardComp f g)).inv ≫
        (Functor.whiskerRight (restrictFunctorIsoPullback g).hom (restrictFunctor f) ≫
          Functor.whiskerLeft (pullback g) (restrictFunctorIsoPullback f).hom) ≫
        (pullbackComp f g).hom := by
  rw [restrictFunctorIsoPullback, restrictFunctorIsoPullback, restrictFunctorIsoPullback,
    ← leftAdjointUniq_comp]
  exact (leftAdjointCompIso_naturality (restrictAdjunction g) (restrictAdjunction f)
    (restrictAdjunction (f ≫ g)) (pullbackPushforwardAdjunction g)
    (pullbackPushforwardAdjunction f) (pullbackPushforwardAdjunction (f ≫ g))
    (pushforwardComp f g)).symm

/-- **K, concrete form**: restriction vs. pullback along `f ≫ g` through `restrictFunctorComp`. -/
lemma restrictFunctorIsoPullback_comp' :
    (restrictFunctorIsoPullback (f ≫ g)).hom =
      (restrictFunctorComp f g).hom ≫
        (Functor.whiskerRight (restrictFunctorIsoPullback g).hom (restrictFunctor f) ≫
          Functor.whiskerLeft (pullback g) (restrictFunctorIsoPullback f).hom) ≫
        (pullbackComp f g).hom := by
  rw [restrictFunctorIsoPullback_comp]
  congr 1
  have h := restrictFunctorComp_inv_eq f g
  exact Iso.inv_ext (by rw [← h, Iso.inv_hom_id])

end AlgebraicGeometry.Scheme.Modules
#print axioms AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback_comp
