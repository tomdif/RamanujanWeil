import RamanujanWeil.Arith.DeuringG6ConstRank
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.GaloisEquivalence
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.LocusBaseChange

/-!
# The quotient by a finite group of translations is a Galois cover

Let `A` be a commutative group object over `Spec k`, `H` a finite subgroup of `A(k)`, and
`Q : A ⟶ B` the quotient by translations (`G6.TranslationQuotient (constJ H)`). Then:

* `H` acts on `A` over `B` by translations (`action`);
* the Galois comparison `∐_{σ ∈ H} A ⟶ A ×_B A` is an isomorphism (`isIso_galoisCoverComparison`),
  read off the cartesian square `H_k × A ⇉ A → B` and the decomposition
  `H_k × A = ∐_{σ ∈ H} A` (`isColimit_constantGroupSchemeTensorCofan`);
* `q` is étale (`etale_q`), since its base change along itself, `H_k × A → A`, is a disjoint union
  of identities (Stacks 0476 for points of étaleness under flat base change).

So Stacks' Galois descent (Tag 0D1V, `Stacks.Descent.nonempty_equivalence_galoisDescentData`)
applies to `q`.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois

open RamanujanWeil.Arith.Deuring.Geom.G6

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A] [IsCommMonObj A]
  (H : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ A)) [Finite H]

attribute [local instance] constModObj

variable {H} (Q : TranslationQuotient (constJ H))

/-- Translation by `h` commutes with the quotient map. -/
lemma translate_comp_q (h : H) : (translate h.1).hom ≫ Q.q = Q.q := by
  have := Q.smul_comp_q (toUnit A ≫ constantGroupSchemePoint H (Spec (.of k)) h) (𝟙 A)
  rw [constPoint_smul, Category.id_comp] at this
  exact this

/-- Translation by `h`, as an automorphism of `A` over `B`. -/
def transIso (h : H) : Over.mk Q.q.left ≅ Over.mk Q.q.left :=
  Over.isoMk ((Over.forget _).mapIso (translate h.1)) (by
    show (translate h.1).hom.left ≫ Q.q.left = Q.q.left
    rw [← Over.comp_left, translate_comp_q])

lemma transIso_hom_left (h : H) : (transIso Q h).hom.left = (translate h.1).hom.left := rfl

/-- The action of `H` on `A` over `B` by translations. -/
def action : Hᵐᵒᵖ →* Aut (Over.mk Q.q.left) where
  toFun σ := transIso Q σ.unop
  map_one' := by
    ext1
    apply Over.OverMorphism.ext
    show (translate (1 : H).1).hom.left = 𝟙 _
    rw [show (translate (1 : H).1) = translateHom H 1 from rfl, map_one]
    rfl
  map_mul' σ τ := by
    ext1
    apply Over.OverMorphism.ext
    show (translate (τ.unop * σ.unop).1).hom.left =
      (translate τ.unop.1).hom.left ≫ (translate σ.unop.1).hom.left
    rw [← Over.comp_left]
    congr 1
    rw [show translate (τ.unop * σ.unop).1 = translateHom H (τ.unop * σ.unop) from rfl,
      mul_comm, map_mul]
    rfl

/-! ### The comparison `∐_σ A ≅ A ×_B A` -/

/-- `H_k × A` is the coproduct of copies of `A`, in `Over (Spec k)`. -/
def sigmaIsoOver : (∐ fun _ : H => A) ≅ constantGroupSchemeObj H (Spec (.of k)) ⊗ A :=
  (colimit.isColimit _).coconePointUniqueUpToIso (isColimit_constantGroupSchemeTensorCofan A)

lemma ι_sigmaIsoOver (σ : H) :
    Sigma.ι (fun _ : H => A) σ ≫ (sigmaIsoOver (H := H)).hom = constantGroupSchemeLeg A σ :=
  colimit.comp_coconePointUniqueUpToIso_hom (isColimit_constantGroupSchemeTensorCofan A) ⟨σ⟩

/-- On underlying schemes. -/
def sigmaIso : (∐ fun _ : H => A.left) ≅ (constantGroupSchemeObj H (Spec (.of k)) ⊗ A).left :=
  asIso (sigmaComparison (Over.forget _) (fun _ : H => A)) ≪≫
    (Over.forget _).mapIso (sigmaIsoOver (H := H))

lemma ι_sigmaIso (σ : H) :
    Sigma.ι (fun _ : H => A.left) σ ≫ (sigmaIso (H := H)).hom = (constantGroupSchemeLeg A σ).left := by
  rw [sigmaIso, Iso.trans_hom, asIso_hom, ← Category.assoc]
  erw [ι_comp_sigmaComparison (Over.forget _) (fun _ : H => A) σ]
  rw [Functor.mapIso_hom, ← Functor.map_comp, ι_sigmaIsoOver]
  rfl

lemma leg_γ (σ : H) :
    constantGroupSchemeLeg A σ ≫ γ[constantGroupSchemeObj H (Spec (.of k)), A] =
      (translate σ.1).hom :=
  constantGroupSchemeLeg_smul A (translateHom H) σ

/-- **The Galois comparison is an isomorphism.** -/
lemma galoisCoverComparison_eq :
    Stacks.Descent.galoisCoverComparison Q.q.left (action Q) =
      sigmaIso.hom ≫ Q.isPullback.isoPullback.hom ≫ (pullbackSymmetry _ _).hom := by
  refine Sigma.hom_ext _ _ fun σ => pullback.hom_ext ?_ ?_
  · rw [Stacks.Descent.galoisCoverComparison_ι_comp_fst]
    rw [← Category.assoc, ι_sigmaIso, Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_fst,
      IsPullback.isoPullback_hom_snd, ← Over.comp_left, constantGroupSchemeLeg_snd]
    rfl
  · rw [Stacks.Descent.galoisCoverComparison_ι_comp_snd]
    rw [← Category.assoc, ι_sigmaIso, Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_snd,
      IsPullback.isoPullback_hom_fst, ← Over.comp_left, leg_γ]
    rfl

instance isIso_galoisCoverComparison :
    IsIso (Stacks.Descent.galoisCoverComparison Q.q.left (action Q)) := by
  rw [galoisCoverComparison_eq]
  infer_instance

/-! ### `q` is étale -/

/-- The projection `H_k × A → A` is étale: it is a disjoint union of identities. -/
lemma etale_snd : Etale (snd (constantGroupSchemeObj H (Spec (.of k))) A).left := by
  have h : (sigmaIso (H := H)).hom ≫ (snd (constantGroupSchemeObj H (Spec (.of k))) A).left =
      Sigma.desc fun _ : H => 𝟙 A.left := by
    refine Sigma.hom_ext _ _ fun σ => ?_
    rw [← Category.assoc, ι_sigmaIso, ← Over.comp_left, constantGroupSchemeLeg_snd,
      Sigma.ι_desc]
    rfl
  have hd : Etale (Sigma.desc fun _ : H => 𝟙 A.left) :=
    HasRingHomProperty.instIsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun _ => inferInstance
  have : (snd (constantGroupSchemeObj H (Spec (.of k))) A).left =
      (sigmaIso (H := H)).inv ≫ Sigma.desc fun _ : H => 𝟙 A.left := by
    rw [← h, Iso.inv_hom_id_assoc]
  rw [this]
  infer_instance

/-- **The quotient map is étale.** -/
theorem etale_q : Etale Q.q.left := by
  have hlfp : LocallyOfFinitePresentation Q.q.left :=
    ((Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
      Q.q.left).mp Q.finiteLocallyFree).2.2
  have hflat : Flat Q.q.left := Q.fqs.1
  have := etale_snd (H := H)
  rw [etale_iff_forall_etaleAt]
  intro a
  set x' := (constantGroupSchemeLeg A (1 : H)).left.base a
  have key := (etaleAt_iff_of_isPullback Q.isPullback (Or.inl hflat) x').2
    ((etale_iff_forall_etaleAt _).1 inferInstance x')
  convert key using 2
  change a = (Over.Hom.left (constantGroupSchemeLeg A (1 : H) ≫
    γ[constantGroupSchemeObj H (Spec (.of k)), A])).base a
  rw [leg_γ, show (translate (1 : H).1) = translateHom H 1 from rfl, map_one]
  rfl

end RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois
