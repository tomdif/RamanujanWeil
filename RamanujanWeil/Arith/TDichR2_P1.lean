import StacksFrontier.AlgebraicGeometry.Cohomology.CechKunneth.BoxSectionsAffine
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.ExternalTensorProductQuasicoherent
import StacksFrontier.Topology.Sheaves.Cohomology.CechKunneth.Transport
import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper
import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FinitePresentationStalk
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Monoidal
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalSheafTensor
import StacksFrontier.AlgebraicGeometry.DerivedVarieties.ExternalTensor.Basic
import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison
import StacksFrontier.AlgebraicGeometry.ModuleLimits.Invertible
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.ExternalTensorProduct
import StacksFrontier.AlgebraicGeometry.AmpleTransport.Basic
import StacksFrontier.AlgebraicGeometry.EulerCharIso.SchemeIsoDegree
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorFirstDifference
import StacksFrontier.AlgebraicGeometry.AmpleCurve.Basic
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CurveInputs
import StacksFrontier.AlgebraicGeometry.ComponentDegrees.Degree
import StacksFrontier.AlgebraicGeometry.CurveDegreeTensor.Devissage
import StacksFrontier.AlgebraicGeometry.InvertibleClasses.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SectionDegree
import StacksFrontier.AlgebraicGeometry.EulerCharTruncation.Basic
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.RiemannRoch
import StacksFrontier.AlgebraicGeometry.Groupoids.CoherentColimit
import StacksFrontier.AlgebraicGeometry.Modules.TensorStalkGenerators
import StacksFrontier.AlgebraicGeometry.CoherentDevissage.Coherence

/-!
# Leaf P1 (Dich), part 1: the Künneth formula for Euler characteristics

The Čech Künneth isomorphism of [Stacks, Tag 0BED] (the body of the not-yet-compiled Stacks
module `Cohomology/CechKunneth/KunnethFormula.lean`, reproduced here verbatim up to namespace,
since that module has no compiled `.olean`; all of its imports are compiled).
-/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry TensorProduct
open Stacks.Cech.Hypercohomology Stacks.CechKunneth

universe u

noncomputable section

namespace RamanujanWeil.Arith.TDichR2

section Cover

variable (X : Scheme.{u})

/-- A finite covering of a scheme by affine opens. -/
structure FiniteAffineCover where
  /-- The index type. -/
  I : Type u
  [fintype : Fintype I]
  [decEq : DecidableEq I]
  /-- The members of the covering. -/
  U : I → X.Opens
  /-- Every member of the covering is affine. -/
  isAffineOpen : ∀ i, IsAffineOpen (U i)
  /-- The members of the covering cover the scheme. -/
  iSup_eq : ⊤ = ⨆ i, U i

attribute [instance] FiniteAffineCover.fintype FiniteAffineCover.decEq

/-- **A quasi-compact scheme has a finite covering by affine opens.** -/
theorem nonempty_finiteAffineCover [CompactSpace X] : Nonempty (FiniteAffineCover X) := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun V : X.affineOpens => ((V : X.Opens) : Set X)) (fun V => (V : X.Opens).isOpen)
    (fun x _ => by
      have hx : x ∈ (⨆ V : X.affineOpens, (V : X.Opens)) := top_eq_iSup_affineOpens X ▸ trivial
      obtain ⟨V, hV⟩ := Opens.mem_iSup.1 hx
      exact Set.mem_iUnion.2 ⟨V, hV⟩)
  refine ⟨⟨t, fun i => (i.1 : X.Opens), fun i => i.1.2, (eq_top_iff.2 fun x _ => ?_).symm⟩⟩
  obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact Opens.mem_iSup.2 ⟨⟨V, hV⟩, hxV⟩

/-- A chosen finite covering of a quasi-compact scheme by affine opens. -/
def finiteAffineCover [CompactSpace X] : FiniteAffineCover X :=
  (nonempty_finiteAffineCover X).some

/-- **On a scheme with affine diagonal the finite intersections of affine opens are affine.** -/
theorem FiniteAffineCover.isAffineOpen_inter [IsAffineHom (pullback.diagonal (terminal.from X))]
    (C : FiniteAffineCover X) {p : ℕ} (s : Fin (p + 1) → C.I) : IsAffineOpen (inter C.U s) :=
  IsAffineOpen.iInf fun j => C.isAffineOpen (s j)

end Cover

/-! ### The product covering -/

section Product

variable {S X Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S) {I J : Type u} (U : I → X.Opens)
  (V : J → Y.Opens)

/-- A point lies in a finite intersection of opens if and only if it lies in each one. -/
theorem mem_iInf_opens {T : TopCat.{u}} {p : ℕ} (W : Fin (p + 1) → Opens T) (x : T) :
    x ∈ (⨅ j, W j) ↔ ∀ j, x ∈ W j := by
  rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
  rfl

/-- **The nerve of the product covering is the box of the nerves**: `pr₁⁻¹` and `pr₂⁻¹` commute
with finite intersections. -/
theorem boxOpen_inter_prodCover {p : ℕ} (σ : Fin (p + 1) → I × J) :
    (boxOpen a b).obj (inter (prodCover U V) σ) =
      inter ((boxOpen a b).obj ∘ prodCover U V) σ := by
  rw [boxOpen_obj, fst_inter_prodCover, snd_inter_prodCover]
  ext z
  change z ∈ ((pullback.fst a b ⁻¹ᵁ (⨅ j, U (σ j).1) ⊓ pullback.snd a b ⁻¹ᵁ (⨅ j, V (σ j).2) :
      (pullback a b).Opens) : Set _) ↔
    z ∈ ((⨅ j, (pullback.fst a b ⁻¹ᵁ U (σ j).1 ⊓ pullback.snd a b ⁻¹ᵁ V (σ j).2) :
      (pullback a b).Opens) : Set _)
  simp only [Opens.coe_inf, Opens.coe_iInf, Set.mem_inter_iff, Set.mem_iInter,
    SetLike.mem_coe, Scheme.Hom.mem_preimage, mem_iInf_opens]
  exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩

/-- The product covering covers the fibre product. -/
theorem iSup_boxOpen_prodCover (hU : ⊤ = ⨆ i, U i) (hV : ⊤ = ⨆ j, V j) :
    ⊤ = ⨆ ij, ((boxOpen a b).obj ∘ prodCover U V) ij := by
  refine (eq_top_iff.2 fun z _ => ?_).symm
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU ▸ trivial : pullback.fst a b z ∈ ⨆ i, U i)
  obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (hV ▸ trivial : pullback.snd a b z ∈ ⨆ j, V j)
  exact Opens.mem_iSup.2 ⟨(i, j), ⟨hi, hj⟩⟩

/-- **The box of two affine opens over an affine base is affine.** -/
theorem isAffineOpen_boxOpen [IsAffine S] (Z : LatProd X.Opens Y.Opens) (hA : IsAffineOpen Z.fst)
    (hB : IsAffineOpen Z.snd) : IsAffineOpen ((boxOpen a b).obj Z) := by
  rw [← image_topChart a b Z hA hB, Scheme.Hom.image_top_eq_opensRange]
  exact isAffineOpen_opensRange _

end Product

section KunnethS

/-! ### The Künneth isomorphism -/

variable {k : Type u} [Field k]

/-- The ring map `k ⟶ Γ(X, 𝒪_X)` of a scheme over `Spec k`. -/
abbrev structureRingHom {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) : k →+* Γ(X, ⊤) :=
  baseRingHom (Scheme.ΓSpecIso (.of k)).inv.hom f

/-- **The cohomology `Hⁿ(X, ℱ)` of a module on a scheme over `k`, as a `k`-module**: Mathlib's
right derived functor of global sections, with scalars restricted along
`k = Γ(Spec k, 𝒪) ⟶ Γ(X, 𝒪_X)`. -/
abbrev cohomologyK {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (F : X.Modules) (n : ℕ) :
    ModuleCat.{u} k :=
  (ModuleCat.restrictScalars (structureRingHom f)).obj
    (((_root_.SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).rightDerived n).obj F)

/-- The ring map `k → Γ(Spec k, 𝒪)` is bijective. -/
theorem bijective_ΓSpecIso_inv : Function.Bijective (Scheme.ΓSpecIso (.of k)).inv.hom :=
  ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv

variable {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
  (CX : FiniteAffineCover X) (CY : FiniteAffineCover Y)
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  [IsAffineHom (pullback.diagonal (terminal.from Y))]
  (F : X.Modules) (G : Y.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]

/-- `Hᵖ(X, ℱ)` computed by a finite affine covering. -/
def cechEquivX (p : ℕ) : H (sectionsK X (structureRingHom f) F) CX.U p ≃ₗ[k] cohomologyK f F p :=
  cechEquiv X (structureRingHom f) F CX.U CX.iSup_eq p
    (bijective_cechClass_of_isAffineOpen X CX.U CX.iSup_eq F
      (fun _ s => CX.isAffineOpen_inter X s) _)

/-- `cechEquivX` carries the class of a Čech cocycle to its class in cohomology, through the
comparison `Stacks.Cech.Hypercohomology.rightDerivedIsoHypercohomology` of Mathlib's right derived
functors with hypercohomology. -/
theorem cechEquivX_Hmk {p : ℕ} (c : Cochain (sectionsK X (structureRingHom f) F) CX.U p)
    (hc : d _ CX.U p c = 0) :
    cechEquivX f CX F p (Hmk _ _ c hc) =
      (rightDerivedIsoHypercohomology X F p).inv.hom
        (classK X (structureRingHom f) F CX.U CX.iSup_eq c hc) :=
  rfl

/-- The nerve of the product covering consists of affine opens. -/
theorem isAffineOpen_inter_boxOpen_prodCover {p : ℕ} (σ : Fin (p + 1) → CX.I × CY.I) :
    IsAffineOpen (inter ((boxOpen f g).obj ∘ prodCover CX.U CY.U) σ) := by
  rw [← boxOpen_inter_prodCover]
  exact isAffineOpen_boxOpen f g _
    ((fst_inter_prodCover CX.U CY.U σ).symm ▸ CX.isAffineOpen_inter X _)
    ((snd_inter_prodCover CX.U CY.U σ).symm ▸ CY.isAffineOpen_inter Y _)

/-- `Hⁿ(X ×_k Y, ℱ ⊠ 𝒢)` computed by the product covering. -/
def cechEquivProd (n : ℕ) :
    H (sectionsK (pullback f g) (structureRingHom (pullback.fst f g ≫ f))
        (externalTensorProduct f g F G)) ((boxOpen f g).obj ∘ prodCover CX.U CY.U) n ≃ₗ[k]
      cohomologyK (pullback.fst f g ≫ f) (externalTensorProduct f g F G) n :=
  cechEquiv (pullback f g) (structureRingHom (pullback.fst f g ≫ f))
    (externalTensorProduct f g F G) _ (iSup_boxOpen_prodCover f g CX.U CY.U CX.iSup_eq CY.iSup_eq)
    n (bijective_cechClass_of_isAffineOpen (pullback f g) _ _ _
      (fun _ σ => isAffineOpen_inter_boxOpen_prodCover f g CX CY σ) _)

/-- `cechEquivProd` carries the class of a Čech cocycle to its class in cohomology. -/
theorem cechEquivProd_Hmk {n : ℕ} (z : Cochain (sectionsK (pullback f g)
      (structureRingHom (pullback.fst f g ≫ f)) (externalTensorProduct f g F G))
      ((boxOpen f g).obj ∘ prodCover CX.U CY.U) n) (hz : d _ _ n z = 0) :
    cechEquivProd f g CX CY F G n (Hmk _ _ z hz) =
      (rightDerivedIsoHypercohomology (pullback f g) (externalTensorProduct f g F G) n).inv.hom
        (classK (pullback f g) (structureRingHom (pullback.fst f g ≫ f))
          (externalTensorProduct f g F G) _
          (iSup_boxOpen_prodCover f g CX.U CY.U CX.iSup_eq CY.iSup_eq) z hz) :=
  rfl

/-- The Čech cohomology of the product covering with coefficients in `ℱ ⊠ 𝒢` is that of the
presheaf `(A, B) ↦ Γ(A, ℱ) ⊗_k Γ(B, 𝒢)` on pairs of opens. -/
def cechEquivBox (n : ℕ) :
    H (extTensor (sectionsK X (structureRingHom f) F) (sectionsK Y (structureRingHom g) G))
        (prodCover CX.U CY.U) n ≃ₗ[k]
      H (sectionsK (pullback f g) (structureRingHom (pullback.fst f g ≫ f))
        (externalTensorProduct f g F G)) ((boxOpen f g).obj ∘ prodCover CX.U CY.U) n :=
  (LinearEquiv.ofBijective _ (bijective_Hmap_of_bijective (prodCover CX.U CY.U)
    (boxMap (Scheme.ΓSpecIso (.of k)).inv.hom f g F G) (fun σ =>
      bijective_boxMap_app _ f g F G _ bijective_ΓSpecIso_inv
        ((fst_inter_prodCover CX.U CY.U σ).symm ▸ CX.isAffineOpen_inter X _)
        ((snd_inter_prodCover CX.U CY.U σ).symm ▸ CY.isAffineOpen_inter Y _)) n)).trans
    (transportEquiv (boxOpen f g) _ (prodCover CX.U CY.U)
      (fun σ => boxOpen_inter_prodCover f g CX.U CY.U σ) n)

/-- **The Künneth isomorphism**, for chosen finite affine coverings. -/
def kunnethIsoOfCovers (n : ℕ) :
    cohomologyK (pullback.fst f g ≫ f) (externalTensorProduct f g F G) n ≃ₗ[k]
      DirectSum {pq : ℕ × ℕ // pq.1 + pq.2 = n}
        (fun pq => cohomologyK f F pq.1.1 ⊗[k] cohomologyK g G pq.1.2) :=
  (cechEquivProd f g CX CY F G n).symm.trans ((cechEquivBox f g CX CY F G n).symm.trans
    ((kunnethEquiv CX.U CY.U (sectionsK X (structureRingHom f) F)
      (sectionsK Y (structureRingHom g) G) n).symm.trans
    ((LinearEquiv.piCongrRight fun pq : Idx n =>
      TensorProduct.congr (cechEquivX f CX F pq.1.1) (cechEquivX g CY G pq.1.2)).trans
      (DirectSum.linearEquivFunOnFintype k (Idx n) _).symm)))


/-- **The Künneth isomorphism** [Stacks, Tag 0BED] (copy of
`Stacks.CechKunneth.kunnethIsoOfAffineDiagonal`). -/
def kunnethIsoOfAffineDiagonal [CompactSpace X] [CompactSpace Y] (n : ℕ) :
    cohomologyK (pullback.fst f g ≫ f) (externalTensorProduct f g F G) n ≃ₗ[k]
      DirectSum {pq : ℕ × ℕ // pq.1 + pq.2 = n}
        (fun pq => cohomologyK f F pq.1.1 ⊗[k] cohomologyK g G pq.1.2) :=
  kunnethIsoOfCovers f g (finiteAffineCover X) (finiteAffineCover Y) F G n

end KunnethS

/-! ### The monoidal structure of the external tensor product
(copied from the uncompiled Stacks module `DerivedVarieties/ExternalTensor/Monoidal.lean`) -/

section RingedSpace

open MonoidalCategory Stacks.SheafOfModules.TensorStalkRingedSpace

variable (X : AlgebraicGeometry.RingedSpace.{u, u})

attribute [local instance] presheafOfModulesMonoidal
  _root_.SheafOfModules.monoidalCategorySheafTensor
  _root_.SheafOfModules.symmetricCategorySheafTensor


/-- A pair of isomorphisms of modules on a ringed space induces an isomorphism of their tensor
products, namely the induced map on tensor products. -/
noncomputable def tensorSheafMapIso {F F' G G' : SheafOfModules.{u} (structureSheafRing X)}
    (e : F ≅ F') (e' : G ≅ G') :
    (((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (F)).obj (G)) ≅
      (((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (F')).obj (G')) :=
  (Functor.uncurry.obj
    (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)).mapIso
      (X := (F, G)) (Y := (F', G')) (Iso.prod e e')

/-- The monoidal structure on modules over a ringed space whose tensor product is
`Stacks.SheafOfModules.TensorStalkRingedSpace.tensorSheaf` and whose unit is the structure sheaf.
-/
noncomputable local instance ringedSpaceMonoidal :
    MonoidalCategory (SheafOfModules.{u} (structureSheafRing X)) :=
  _root_.SheafOfModules.monoidalCategorySheafTensor X.sheaf

/-- The monoidal structure `ringedSpaceMonoidal` on modules over a ringed space is braided. -/
noncomputable local instance ringedSpaceBraided :
    BraidedCategory (SheafOfModules.{u} (structureSheafRing X)) :=
  (_root_.SheafOfModules.symmetricCategorySheafTensor X.sheaf).toBraidedCategory

/-- Tensoring with the structure sheaf on the left changes nothing. -/
noncomputable def tensorSheafUnitLeft (F : SheafOfModules.{u} (structureSheafRing X)) :
    (((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj
      ((SheafOfModules.unit (structureSheafRing X)))).obj (F)) ≅ F :=
  (_root_.SheafOfModules.monoidalCategorySheafTensor X.sheaf).toMonoidalCategoryStruct.leftUnitor F

/-- Tensoring with the structure sheaf on the right changes nothing. -/
noncomputable def tensorSheafUnitRight (F : SheafOfModules.{u} (structureSheafRing X)) :
    (((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (F)).obj
      ((SheafOfModules.unit (structureSheafRing X)))) ≅ F :=
  (_root_.SheafOfModules.monoidalCategorySheafTensor X.sheaf).toMonoidalCategoryStruct.rightUnitor F

/-- The tensor product of modules on a ringed space is associative. -/
noncomputable def tensorSheafAssoc (F G H : SheafOfModules.{u} (structureSheafRing X)) :
    (((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj
        (((((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (F)).obj
          (G))))).obj (H)) ≅
      (((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (F)).obj
        (((((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (G)).obj
          (H))))) :=
  (_root_.SheafOfModules.monoidalCategorySheafTensor X.sheaf).toMonoidalCategoryStruct.associator
    F G H

/-- The middle two factors of a fourfold tensor product of modules on a ringed space may be
exchanged. -/
noncomputable def tensorSheafInterchange
    (A B C D : SheafOfModules.{u} (structureSheafRing X)) :
    (((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj
        (((((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (A)).obj
          (B))))).obj
        (((((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (C)).obj
          (D))))) ≅
      (((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj
        (((((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (A)).obj
          (C))))).obj
        (((((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (B)).obj
          (D))))) :=
  α_ A B (C ⊗ D) ≪≫
    whiskerLeftIso A ((α_ B C D).symm ≪≫ whiskerRightIso (β_ B C) D ≪≫ α_ C B D) ≪≫
    (α_ A C (B ⊗ D)).symm


end RingedSpace

section SchemeT

open MonoidalCategory

variable {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- The external tensor product of the two structure sheaves is the structure sheaf of the
fibre product. -/
noncomputable def externalTensorProductUnitIso :
    externalTensorProduct f g (SheafOfModules.unit X.ringCatSheaf)
        (SheafOfModules.unit Y.ringCatSheaf) ≅
      SheafOfModules.unit (pullback f g).ringCatSheaf :=
  tensorSheafMapIso (pullback f g).toRingedSpace
      (AlgebraicGeometry.Scheme.Modules.pullbackUnitIso (pullback.fst f g))
      (AlgebraicGeometry.Scheme.Modules.pullbackUnitIso (pullback.snd f g)) ≪≫
    tensorSheafUnitLeft (pullback f g).toRingedSpace _

/-- The external tensor product commutes with tensor products: the tensor product of
`E ⊠ G` and `E' ⊠ G'` on `X ×_S Y` is `(E ⊗ E') ⊠ (G ⊗ G')`. -/
noncomputable def externalTensorProductTensorIso
    (E E' : X.Modules) (G G' : Y.Modules) :
    (((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨(((pullback f g).toRingedSpace)).presheaf, (((pullback f g).toRingedSpace)).IsSheaf⟩).obj
        ((externalTensorProduct f g E G))).obj ((externalTensorProduct f g E' G'))) ≅
      externalTensorProduct f g
        ((((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (E)).obj (E')))
        ((((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩).obj (G)).obj (G'))) :=
  tensorSheafInterchange (pullback f g).toRingedSpace _ _ _ _ ≪≫
    tensorSheafMapIso (pullback f g).toRingedSpace
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso (pullback.fst f g) E E').symm
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso (pullback.snd f g) G G').symm


end SchemeT

/-! ### Stacks 0BEP on a surface (copied from the uncompiled
`Variety/NumericalIntersections/SurfaceEulerCharacteristic.lean`) -/

section Surface

/-- The tensor product of two invertible modules on a scheme is invertible (the instance the
original file obtained from the uncompiled `SectionProduct/Tensor.lean`). -/
instance isInvertible_tensorObj' {Z : Scheme.{u}} (A B : Z.Modules)
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 B] :
    SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 (Scheme.Modules.tensorObj A B) :=
  Stacks.SheafOfModules.isInvertible_tensorSheaf _ _ _ _

open Stacks.SheafOfModules.Invertible


variable (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p]

/-- A sum over the four subsets of `Fin 2`. -/
private theorem sum_finset_fin_two {M : Type*} [AddCommMonoid M] (g : Finset (Fin 2) → M) :
    ∑ T, g T = g ∅ + g {0} + g {1} + g {0, 1} := by
  rw [show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  abel

/-- The Euler characteristics of isomorphic modules, the first computed over `𝟙 X ≫ p`. -/
private theorem eulerCharacteristic_id_comp_eq_of_iso {F G : X.Modules} [F.IsCoherent]
    [G.IsCoherent] (e : F ≅ G) :
    @eulerCharacteristic k _ X (𝟙 X ≫ p) inferInstance F ‹_› = eulerCharacteristic k p G := by
  rw [eulerCharacteristic_eq_of_iso k (𝟙 X ≫ p) e]
  simp only [Category.id_comp]

/-- **The intersection pairing on a surface through Euler characteristics**: for invertible
modules `𝓝`, `𝓛` on a scheme `X` of dimension at most two, proper over `k`,

`(𝓝 · 𝓛) = χ(X, 𝓝 ⊗ 𝓛) - χ(X, 𝓝) - χ(X, 𝓛) + χ(X, 𝒪_X)`.

This is the definition of [Stacks, Tag 0BEP] for `d = 2`, the four twists
`𝒪_X ⊗ 𝓝^{⊗ a} ⊗ 𝓛^{⊗ b}`, `a, b ∈ {0, 1}`, being identified with `𝒪_X`, `𝓝`, `𝓛` and
`𝓝 ⊗ 𝓛` by the unit constraints of the tensor product. -/
theorem intersectionNumber_two_eq_eulerCharacteristic (hX : topologicalKrullDim X ≤ (2 : ℕ))
    (F : Fin 2 → X.Modules) [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (F j)] :
    intersectionNumber k p (𝟙 X) 2 hX F =
      @eulerCharacteristic k _ X p _ (Scheme.Modules.tensorObj (F 0) (F 1))
          (SheafOfModules.isCoherent_of_isInvertible k p _) -
        @eulerCharacteristic k _ X p _ (F 0) (SheafOfModules.isCoherent_of_isInvertible k p _) -
        @eulerCharacteristic k _ X p _ (F 1) (SheafOfModules.isCoherent_of_isInvertible k p _) +
        @eulerCharacteristic k _ X p _ (SheafOfModules.unit X.ringCatSheaf)
          (Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k p) := by
  have := SheafOfModules.isCoherent_of_isInvertible k p (F 0)
  have := SheafOfModules.isCoherent_of_isInvertible k p (F 1)
  have := SheafOfModules.isCoherent_of_isInvertible k p (Scheme.Modules.tensorObj (F 0) (F 1))
  have : (SheafOfModules.unit X.ringCatSheaf : X.Modules).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k p
  rw [intersectionNumber_eq_sum_eulerCharacteristic, sum_finset_fin_two]
  have hN := tensorPowerOneIso X.presheaf X.ringCatSheaf.2 _ ≪≫
    (Scheme.Modules.pullbackId X).app (F 0)
  have hL := tensorPowerOneIso X.presheaf X.ringCatSheaf.2 _ ≪≫
    (Scheme.Modules.pullbackId X).app (F 1)
  have key : ∀ (T : Finset (Fin 2)) (G : X.Modules) [G.IsCoherent],
      (twistedSheaf (SheafOfModules.unit X.ringCatSheaf)
        (fun j => (Scheme.Modules.pullback (𝟙 X)).obj (F j))
        (fun j => if j ∈ T then 1 else 0) ≅ G) →
      @eulerCharacteristic k _ X (𝟙 X ≫ p) inferInstance (twistedSheaf
        (SheafOfModules.unit X.ringCatSheaf)
        (fun j => (Scheme.Modules.pullback (𝟙 X)).obj (F j))
        (fun j => if j ∈ T then 1 else 0))
        (isCoherent_twistedSheafUnitPullback k p (𝟙 X) F _) = eulerCharacteristic k p G :=
    fun T G _ e =>
      have := isCoherent_twistedSheafUnitPullback k p (𝟙 X) F
        (fun j => if j ∈ T then 1 else 0)
      eulerCharacteristic_id_comp_eq_of_iso k p e
  rw [key ∅ (SheafOfModules.unit X.ringCatSheaf)
      (tensorProductIso X.presheaf X.ringCatSheaf.2
          (tensorProductIso X.presheaf X.ringCatSheaf.2 (Iso.refl _)
            (tensorPowerReindex X.presheaf X.ringCatSheaf.2 _ (by decide : _ = (0 : ℤ))))
          (tensorPowerReindex X.presheaf X.ringCatSheaf.2 _ (by decide : _ = (0 : ℤ))) ≪≫
        tensorProductRightUnitor X.presheaf X.ringCatSheaf.2 _ ≪≫
        tensorProductRightUnitor X.presheaf X.ringCatSheaf.2 _),
    key {0} (F 0)
      (tensorProductIso X.presheaf X.ringCatSheaf.2
          (tensorProductIso X.presheaf X.ringCatSheaf.2 (Iso.refl _)
            (tensorPowerReindex X.presheaf X.ringCatSheaf.2 _ (by decide : _ = (1 : ℤ))))
          (tensorPowerReindex X.presheaf X.ringCatSheaf.2 _ (by decide : _ = (0 : ℤ))) ≪≫
        tensorProductRightUnitor X.presheaf X.ringCatSheaf.2 _ ≪≫
        tensorProductLeftUnitor X.presheaf X.ringCatSheaf.2 _ ≪≫ hN),
    key {1} (F 1)
      (tensorProductIso X.presheaf X.ringCatSheaf.2
          (tensorProductIso X.presheaf X.ringCatSheaf.2 (Iso.refl _)
            (tensorPowerReindex X.presheaf X.ringCatSheaf.2 _ (by decide : _ = (0 : ℤ))))
          (tensorPowerReindex X.presheaf X.ringCatSheaf.2 _ (by decide : _ = (1 : ℤ))) ≪≫
        tensorProductIso X.presheaf X.ringCatSheaf.2
          (tensorProductRightUnitor X.presheaf X.ringCatSheaf.2 _) (Iso.refl _) ≪≫
        tensorProductLeftUnitor X.presheaf X.ringCatSheaf.2 _ ≪≫ hL),
    key {0, 1} (Scheme.Modules.tensorObj (F 0) (F 1))
      (tensorProductIso X.presheaf X.ringCatSheaf.2
          (tensorProductIso X.presheaf X.ringCatSheaf.2 (Iso.refl _)
            (tensorPowerReindex X.presheaf X.ringCatSheaf.2 _ (by decide : _ = (1 : ℤ))))
          (tensorPowerReindex X.presheaf X.ringCatSheaf.2 _ (by decide : _ = (1 : ℤ))) ≪≫
        tensorProductIso X.presheaf X.ringCatSheaf.2
          (tensorProductLeftUnitor X.presheaf X.ringCatSheaf.2 _ ≪≫ hN) hL)]
  have h2 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  simp only [Finset.card_empty, Finset.card_singleton, h2]
  ring

end Surface

/-! ### Additivity of the degree (copied from the uncompiled
`AmpleDegreeCriterion/ComponentPositivity.lean`) -/

section Degree

open Stacks.SheafOfModules.Invertible (tensorPower tensorPower_isInvertible)

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-! ### The invertible case of [Stacks, Tag 0AYX] -/

/-- **The invertible case of [Stacks, Tag 0AYX]**: `deg(ℳ ⊗ 𝒩) = deg(ℳ) + deg(𝒩)` for `ℳ` and
`𝒩` invertible on a scheme proper of dimension at most one over a field. **No hypothesis.**

Both ranks are one, so the tag's `rank(ℳ)·deg(𝒩) + rank(𝒩)·deg(ℳ)` reads as the plain sum. The
three invertibility witnesses are explicit arguments rather than instances, matching the
hypothesis `hadd` of `AlgebraicGeometry.invertibleCurveDegree_tensorPower_eq_mul`; this is no
strengthening, because the body of `AlgebraicGeometry.invertibleCurveDegree` does not mention its
instance argument, so any two witnesses give the same degree.

This supersedes `AlgebraicGeometry.invertibleCurveDegree_tensorSheaf_eq_add_of_devissage`, which
reaches the same equation through the dévissage of [Stacks, Tag 01YH] and [Stacks, Tag 02O6]; the
rank-general tag is proved outright, and the invertible case is read off it. -/
theorem invertibleCurveDegree_tensorSheaf_eq_add_of_topologicalKrullDim_le_one [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (M N : X.Modules)
    (hM : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M)
    (hN : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N)
    (hMN : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.toRingedSpace.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.toRingedSpace.presheaf)
          (forget₂ CommRingCat RingCat)
          ((structureSheafRing X.toRingedSpace).property)⟩).obj (M)).obj (N)))) :
    @invertibleCurveDegree k _ X f _ hdim
        ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.toRingedSpace.presheaf,
          Presheaf.isSheaf_of_isSheaf_comp _ (X.toRingedSpace.presheaf)
            (forget₂ CommRingCat RingCat)
            ((structureSheafRing X.toRingedSpace).property)⟩).obj (M)).obj (N))) hMN =
      @invertibleCurveDegree k _ X f _ hdim M hM +
        @invertibleCurveDegree k _ X f _ hdim N hN := by
  have := hM
  have := hN
  have := hMN
  have h := curveDegree_tensorSheaf_eq_add_of_topologicalKrullDim_le_one k f hdim M N 1 1
  have e : ∀ (P : X.Modules) (hP : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P),
      @invertibleCurveDegree k _ X f _ hdim P hP = curveDegree k f hdim P 1 := fun P hP =>
    have := hP
    have := SheafOfModules.isFiniteLocallyFreeOfRank_one_of_isInvertible X P
    invertibleCurveDegree_eq_curveDegree k f hdim P
  have hTfl : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.toRingedSpace.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.toRingedSpace.presheaf)
          (forget₂ CommRingCat RingCat)
          ((structureSheafRing X.toRingedSpace).property)⟩).obj (M)).obj (N))) 1 :=
    SheafOfModules.isFiniteLocallyFreeOfRank_one_of_isInvertible X _
  have hspell : @curveDegree k _ X f _ hdim
        ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.toRingedSpace.presheaf,
          Presheaf.isSheaf_of_isSheaf_comp _ (X.toRingedSpace.presheaf)
            (forget₂ CommRingCat RingCat)
            ((structureSheafRing X.toRingedSpace).property)⟩).obj (M)).obj (N))) 1 hTfl
      = @curveDegree k _ X f _ hdim
        ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨((X.toRingedSpace)).presheaf,
          ((X.toRingedSpace)).IsSheaf⟩).obj (M)).obj (N))) (1 * 1)
        (SheafOfModules.isFiniteLocallyFreeOfRank_tensorSheaf X M N 1 1) := rfl
  rw [e M hM, e N hN, e _ hMN, hspell, h]
  push_cast
  ring

end Degree

/-! ### Künneth for dimensions and Euler characteristics -/

section Euler

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))

/-- `cohomologyK` is `cohomologyOverField`. -/
theorem cohomologyK_eq (F : X.Modules) (n : ℕ) :
    cohomologyK f F n = cohomologyOverField k f F n := rfl

/-- A scheme proper over a field has affine diagonal. -/
theorem isAffineHom_diagonal [IsProper f] : IsAffineHom (pullback.diagonal (terminal.from X)) := by
  have : IsSeparated (terminal.from X) := by
    rw [show terminal.from X = f ≫ terminal.from _ from terminal.hom_ext _ _]
    infer_instance
  infer_instance

/-- A scheme proper over a field is quasi-compact. -/
theorem compactSpace_of_isProper [IsProper f] : CompactSpace X :=
  QuasiCompact.compactSpace_of_compactSpace f

/-- **Künneth for dimensions**: `hⁿ(X ×_k Y, F ⊠ G) = ∑_{p+q=n} hᵖ(F) h^q(G)`. -/
theorem finrank_cohomology_externalTensorProduct [IsProper f] [IsProper g]
    (F : X.Modules) (G : Y.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]
    (hF : ∀ p, FiniteDimensional k (cohomologyOverField k f F p))
    (hG : ∀ q, FiniteDimensional k (cohomologyOverField k g G q)) (n : ℕ) :
    Module.finrank k (cohomologyOverField k (pullback.fst f g ≫ f)
        (externalTensorProduct f g F G) n) =
      ∑ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n},
        Module.finrank k (cohomologyOverField k f F pq.1.1) *
          Module.finrank k (cohomologyOverField k g G pq.1.2) := by
  have := isAffineHom_diagonal f
  have := isAffineHom_diagonal g
  have := compactSpace_of_isProper f
  have := compactSpace_of_isProper g
  haveI : ∀ p, FiniteDimensional k (cohomologyK f F p) := hF
  haveI : ∀ q, FiniteDimensional k (cohomologyK g G q) := hG
  rw [← cohomologyK_eq, (kunnethIsoOfAffineDiagonal f g F G n).finrank_eq,
    Module.finrank_directSum]
  refine Finset.sum_congr rfl fun pq _ => ?_
  exact Module.finrank_tensorProduct

/-- The combinatorial core: a Cauchy product of two sequences supported in `{0, 1}`. -/
theorem finsum_antidiagonal_mul (a b : ℕ → ℤ) (ha : ∀ p, 2 ≤ p → a p = 0)
    (hb : ∀ q, 2 ≤ q → b q = 0) :
    ∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
        ∑ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, a pq.1.1 * b pq.1.2 =
      (a 0 - a 1) * (b 0 - b 1) := by
  have hI : ∀ n (h : ℕ × ℕ → ℤ),
      ∑ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, h pq.1 = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, h x :=
    fun n h => (Finset.sum_subtype (Finset.HasAntidiagonal.antidiagonal n)
      (fun x => Finset.HasAntidiagonal.mem_antidiagonal) h).symm
  have hz : ∀ n, 3 ≤ n →
      ∑ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, a pq.1.1 * b pq.1.2 = 0 := by
    intro n hn
    refine Finset.sum_eq_zero fun pq _ => ?_
    rcases le_or_gt 2 pq.1.1 with h | h
    · rw [ha _ h, zero_mul]
    · rw [hb _ (by have := pq.2; omega), mul_zero]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 3) _ (by
    intro n hn
    simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hn ⊢
    by_contra h
    exact hn (by rw [hz n (by omega), mul_zero]))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [hI 0 (fun x => a x.1 * b x.2), hI 1 (fun x => a x.1 * b x.2),
    hI 2 (fun x => a x.1 * b x.2)]
  simp [Finset.Nat.sum_antidiagonal_succ, ha 2 le_rfl, hb 2 le_rfl]
  ring

/-- **Künneth for Euler characteristics on a product of curves**:
`χ(X ×_k Y, F ⊠ G) = χ(X, F) · χ(Y, G)` when `dim X, dim Y ≤ 1`. -/
theorem eulerCharacteristic_externalTensorProduct [IsProper f] [IsProper g]
    (hX : topologicalKrullDim X ≤ 1) (hY : topologicalKrullDim Y ≤ 1)
    (F : X.Modules) (G : Y.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]
    [F.IsCoherent] [G.IsCoherent] [(externalTensorProduct f g F G).IsCoherent] :
    eulerCharacteristic k (pullback.fst f g ≫ f) (externalTensorProduct f g F G) =
      eulerCharacteristic k f F * eulerCharacteristic k g G := by
  have hF := fun p => finiteDimensional_cohomologyOverField_of_isProper k f F p
  have hG := fun q => finiteDimensional_cohomologyOverField_of_isProper k g G q
  rw [eulerCharacteristic_eq_finsum]
  simp_rw [finrank_cohomology_externalTensorProduct f g F G hF hG]
  push_cast
  rw [finsum_antidiagonal_mul (fun p => (Module.finrank k (cohomologyOverField k f F p) : ℤ))
      (fun q => (Module.finrank k (cohomologyOverField k g G q) : ℤ))
      (fun p hp => by
        have := ModuleCat.subsingleton_of_isZero (isZero_cohomologyOverField_two_le k f hX F p hp)
        simp [Module.finrank_zero_of_subsingleton])
      (fun q hq => by
        have := ModuleCat.subsingleton_of_isZero (isZero_cohomologyOverField_two_le k g hY G q hq)
        simp [Module.finrank_zero_of_subsingleton]),
    eulerCharacteristic_eq_sub_of_isZero k f F (isZero_cohomologyOverField_two_le k f hX F),
    eulerCharacteristic_eq_sub_of_isZero k g G (isZero_cohomologyOverField_two_le k g hY G)]

end Euler

/-! ### Leaf P1 -/

section Final

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))

/-- The external tensor product of invertible modules is invertible. -/
instance isInvertible_externalTensorProduct (M : X.Modules) (M' : Y.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M'] :
    SheafOfModules.IsInvertible (pullback f g).presheaf (pullback f g).ringCatSheaf.2
      (externalTensorProduct f g M M') := by
  have h1 := isInvertible_pullbackObj (pullback.fst f g) M
  have h2 := isInvertible_pullbackObj (pullback.snd f g) M'
  exact Stacks.SheafOfModules.isInvertible_tensorSheaf _ _ _ _

/-- The family `![T, T]` of an invertible module consists of invertible modules. -/
instance isInvertible_vecTwo' {Z : Scheme.{u}} (T : Z.Modules)
    [h : SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 T] (j : Fin 2) :
    SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 (![T, T] j) := by
  fin_cases j <;> exact h

end Final

/-! ### Leaf P1: `(M ⊠ M')² = 2 · deg M · deg M'` -/

section Main

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))

/-- `M ⊗ M` of an invertible module is invertible. -/
theorem isInvertible_tensorSelf {Z : Scheme.{u}} (M : Z.Modules)
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 M] :
    SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2
      ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨Z.toRingedSpace.presheaf,
        Z.toRingedSpace.IsSheaf⟩).obj M).obj M)) :=
  Stacks.SheafOfModules.isInvertible_tensorSheaf _ _ _ _

/-- Riemann–Roch for an invertible module on a curve with `H⁰(𝒪) = k`, in the form used below:
`χ(M) = deg M + χ(𝒪)`. -/
theorem euler_eq_deg_add [IsProper f] [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)]
    (hX : topologicalKrullDim X ≤ 1) (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] [M.IsCoherent]
    [(SheafOfModules.unit X.ringCatSheaf : X.Modules).IsCoherent] :
    eulerCharacteristic k f M = invertibleCurveDegree k f hX M +
      eulerCharacteristic k f (SheafOfModules.unit X.ringCatSheaf) := by
  have h1 := eulerCharacteristic_eq_invertibleCurveDegree_add_genus k f hX M
  have h2 := eulerCharacteristic_unit_eq_one_sub_genus k f hX
  rw [h1, h2]
  ring

/-- **Leaf P1.** For proper curves `X`, `Y` over a field `k` with `H⁰(𝒪) = k` and invertible
modules `M` on `X`, `M'` on `Y`, the self-intersection of `M ⊠ M'` on the surface `X ×_k Y` is
`(M ⊠ M')² = 2 · deg M · deg M'`. -/
theorem selfInt_externalTensor [IsProper f] [IsProper g]
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)]
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop)]
    (hX : topologicalKrullDim X ≤ 1) (hY : topologicalKrullDim Y ≤ 1)
    (hdim : topologicalKrullDim (Limits.pullback f g : Scheme.{u}) ≤ ((2 : ℕ) : WithBot ℕ∞))
    (M : X.Modules) (M' : Y.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M'] :
    intersectionNumber k (pullback.fst f g ≫ f) (𝟙 _) 2 hdim
        ![externalTensorProduct f g M M', externalTensorProduct f g M M'] =
      2 * invertibleCurveDegree k f hX M * invertibleCurveDegree k g hY M' := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  have hMM := isInvertible_tensorSelf M
  have hMM' := isInvertible_tensorSelf M'
  have cM := SheafOfModules.isCoherent_of_isInvertible k f M
  have cM' := SheafOfModules.isCoherent_of_isInvertible k g M'
  have cMM := SheafOfModules.isCoherent_of_isInvertible k f
    ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.toRingedSpace.presheaf,
        X.toRingedSpace.IsSheaf⟩).obj M).obj M))
  have cMM' := SheafOfModules.isCoherent_of_isInvertible k g
    ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨Y.toRingedSpace.presheaf,
        Y.toRingedSpace.IsSheaf⟩).obj M').obj M'))
  have cOX := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k f
  have cOY := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k g
  have qM := AlgebraicGeometry.GroupoidScheme.isQuasicoherent_of_isCoherent M cM
  have qM' := AlgebraicGeometry.GroupoidScheme.isQuasicoherent_of_isCoherent M' cM'
  have qMM := AlgebraicGeometry.GroupoidScheme.isQuasicoherent_of_isCoherent _ cMM
  have qMM' := AlgebraicGeometry.GroupoidScheme.isQuasicoherent_of_isCoherent _ cMM'
  have qOX := AlgebraicGeometry.GroupoidScheme.isQuasicoherent_of_isCoherent _ cOX
  have qOY := AlgebraicGeometry.GroupoidScheme.isQuasicoherent_of_isCoherent _ cOY
  have cT := SheafOfModules.isCoherent_of_isInvertible k (pullback.fst f g ≫ f)
    (externalTensorProduct f g M M')
  have iTT := isInvertible_externalTensorProduct f g
      ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.toRingedSpace.presheaf,
        X.toRingedSpace.IsSheaf⟩).obj M).obj M))
      ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨Y.toRingedSpace.presheaf,
        Y.toRingedSpace.IsSheaf⟩).obj M').obj M'))
  have cTT := SheafOfModules.isCoherent_of_isInvertible k (pullback.fst f g ≫ f)
    (externalTensorProduct f g
      ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.toRingedSpace.presheaf,
        X.toRingedSpace.IsSheaf⟩).obj M).obj M))
      ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨Y.toRingedSpace.presheaf,
        Y.toRingedSpace.IsSheaf⟩).obj M').obj M')))
  have cTT0 := SheafOfModules.isCoherent_of_isInvertible k (pullback.fst f g ≫ f)
    (Scheme.Modules.tensorObj (externalTensorProduct f g M M') (externalTensorProduct f g M M'))
  have cO := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (pullback.fst f g ≫ f)
  have cOO : (externalTensorProduct f g (SheafOfModules.unit X.ringCatSheaf)
      (SheafOfModules.unit Y.ringCatSheaf)).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (externalTensorProductUnitIso f g)
  -- the three Künneth identities
  have hT := eulerCharacteristic_externalTensorProduct f g hX hY M M'
  have hTT := eulerCharacteristic_externalTensorProduct f g hX hY
      ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.toRingedSpace.presheaf,
        X.toRingedSpace.IsSheaf⟩).obj M).obj M))
      ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨Y.toRingedSpace.presheaf,
        Y.toRingedSpace.IsSheaf⟩).obj M').obj M'))
  have hO := eulerCharacteristic_externalTensorProduct f g hX hY
      (SheafOfModules.unit X.ringCatSheaf) (SheafOfModules.unit Y.ringCatSheaf)
  have eTT : eulerCharacteristic k (pullback.fst f g ≫ f)
      (Scheme.Modules.tensorObj (externalTensorProduct f g M M')
        (externalTensorProduct f g M M')) =
      eulerCharacteristic k (pullback.fst f g ≫ f) (externalTensorProduct f g
        ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.toRingedSpace.presheaf,
          X.toRingedSpace.IsSheaf⟩).obj M).obj M))
        ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨Y.toRingedSpace.presheaf,
          Y.toRingedSpace.IsSheaf⟩).obj M').obj M'))) :=
    eulerCharacteristic_eq_of_iso k _ (externalTensorProductTensorIso f g M M M' M')
  have eO : eulerCharacteristic k (pullback.fst f g ≫ f)
      (SheafOfModules.unit (pullback f g).ringCatSheaf) =
      eulerCharacteristic k (pullback.fst f g ≫ f) (externalTensorProduct f g
        (SheafOfModules.unit X.ringCatSheaf) (SheafOfModules.unit Y.ringCatSheaf)) :=
    eulerCharacteristic_eq_of_iso k _ (externalTensorProductUnitIso f g).symm
  -- Riemann–Roch on the factors
  have rM := euler_eq_deg_add f hX M
  have rM' := euler_eq_deg_add g hY M'
  have rMM := euler_eq_deg_add f hX
    ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.toRingedSpace.presheaf,
        X.toRingedSpace.IsSheaf⟩).obj M).obj M))
  have rMM' := euler_eq_deg_add g hY
    ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨Y.toRingedSpace.presheaf,
        Y.toRingedSpace.IsSheaf⟩).obj M').obj M'))
  have dMM := invertibleCurveDegree_tensorSheaf_eq_add_of_topologicalKrullDim_le_one k f hX
    M M ‹_› ‹_› hMM
  have dMM' := invertibleCurveDegree_tensorSheaf_eq_add_of_topologicalKrullDim_le_one k g hY
    M' M' ‹_› ‹_› hMM'
  rw [intersectionNumber_two_eq_eulerCharacteristic k (pullback.fst f g ≫ f) hdim]
  change eulerCharacteristic k (pullback.fst f g ≫ f)
      (Scheme.Modules.tensorObj (externalTensorProduct f g M M')
        (externalTensorProduct f g M M')) -
    eulerCharacteristic k (pullback.fst f g ≫ f) (externalTensorProduct f g M M') -
    eulerCharacteristic k (pullback.fst f g ≫ f) (externalTensorProduct f g M M') +
    eulerCharacteristic k (pullback.fst f g ≫ f)
      (SheafOfModules.unit (pullback f g).ringCatSheaf) = _
  rw [eTT, eO, hTT, hT, hO, rMM, rMM', rM, rM']
  erw [dMM, dMM']
  ring

end Main

end RamanujanWeil.Arith.TDichR2
