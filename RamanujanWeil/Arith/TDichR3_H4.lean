import RamanujanWeil.Arith.DeuringG1Frob
import RamanujanWeil.Arith.DeuringDescentTwist
import RamanujanWeil.Arith.DeuringG7ThetaJ

/-!
# Leaf H4 — a pointed genus-one curve in an abelian variety is an elliptic subgroup up to
translation

Let `k` be algebraically closed, `B` an abelian variety over `k`, `X` a smooth projective
geometrically irreducible curve of genus one over `k` with a rational point `σ`, and
`incl : X ⟶ B` a `k`-morphism. Then there is an abelian variety `C` of dimension one (the Jacobian
`Pic⁰_{X/k}`) with an isomorphism `e : C ≅ X` over `k` sending the unit to `σ`, such that

  `e ≫ incl ≫ transl (incl(σ))⁻¹ : C ⟶ B`

is a homomorphism.

Proof: `C = Pic⁰_{X/k}` on a big fppf site containing `X` and `Spec k`; the Abel–Jacobi map
`aj : X ⟶ C` is an isomorphism in genus one (`Abel.isIso_abelJacobi_of_genus_eq_one`) and sends
`σ` to the unit (`Abel.basePtO_comp_abelJacobi`); `e = aj⁻¹`. The composite is pointed, hence a
homomorphism by rigidity (`Descent.isMonHom_of_pointed'`). `dim C = genus X = 1` as in Stacks'
`exists_jacobian_data_abelianVarietyDimension_eq_genus`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.H4

open RamanujanWeil.Arith.Deuring.Geom RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ
  RamanujanWeil.Arith.Deuring.Descent Stacks.PicardFunctor Stacks.Groupoids

variable {k : Type u} [Field k]

/-- The point `incl(σ)` of `B`. -/
def imPt {B : Over (Spec (.of k))} {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ sX = 𝟙 _) (incl : X ⟶ B.left) (hι : incl ≫ B.hom = sX) :
    𝟙_ (Over (Spec (.of k))) ⟶ B :=
  Over.homMk (σ ≫ incl) (by rw [Category.assoc, hι, hσ]; rfl)

theorem transl_left_comp_hom {B : Over (Spec (.of k))} [GrpObj B]
    (b : 𝟙_ (Over (Spec (.of k))) ⟶ B) : (transl b).left ≫ B.hom = B.hom :=
  Over.w (transl b)

/-- Translation by `b⁻¹` sends `b` to the unit. -/
theorem pt_comp_transl_inv {B : Over (Spec (.of k))} [GrpObj B]
    (b : 𝟙_ (Over (Spec (.of k))) ⟶ B) : b ≫ transl b⁻¹ = η[B] := by
  rw [transl, MonObj.comp_mul, Category.comp_id, ← Category.assoc,
    toUnit_unique (b ≫ toUnit B) (𝟙 _), Category.id_comp, mul_inv_cancel]
  exact (Hom.one_def).trans (Category.id_comp _)

/-- **Leaf H4.** A pointed smooth projective genus-one curve `X` mapping to an abelian variety
`B` is, up to the translation by `incl(σ)⁻¹`, a homomorphism from an elliptic curve: there is an
abelian variety `C` of dimension one and an isomorphism `e : C ≅ X` over `k` with `e(0) = σ`
such that `e ≫ incl ≫ transl (incl(σ))⁻¹` is (the underlying morphism of) a homomorphism `C ⟶ B`. -/
theorem elliptic_of_genus_one [IsAlgClosed k] (B : Over (Spec (.of k))) [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety k B] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    [IsCurve k sX] [GeometricallyIrreducible sX] [Smooth sX] [IsProper sX]
    [IsProjectiveVariety k sX] (hg : genus sX = 1)
    (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ sX = 𝟙 _) (incl : X ⟶ B.left) (hι : incl ≫ B.hom = sX) :
    ∃ (C : Over (Spec (.of k))) (_ : GrpObj C) (_ : AlgebraicGeometry.IsAbelianVariety k C)
      (e : C.left ≅ X), e.hom ≫ sX = C.hom ∧ η[C].left ≫ e.hom = σ ∧
      abelianVarietyDimension C = 1 ∧
      ∃ φ : C ⟶ B, IsMonHom φ ∧
        φ.left = e.hom ≫ incl ≫ (transl (imPt sX σ hσ incl hι)⁻¹).left := by
  classical
  let S₀ : Set Scheme.{u} := {X, Spec (.of k)}
  have : Small.{u} S₀ := by dsimp [S₀]; infer_instance
  obtain ⟨Bs, hB⟩ := BigFppfSite.exists_containing S₀
  have hX : Bs.Contains X := hB X (by simp [S₀])
  have hk : Bs.Contains (Spec (.of k)) := hB _ (by simp [S₀])
  let f : Bs.obj hX ⟶ Bs.obj hk := ObjectProperty.homMk sX
  have : IsCurve k (Bs.inclusion.map f) := ‹IsCurve k sX›
  have : Smooth (Bs.inclusion.map f) := ‹Smooth sX›
  have : IsProper (Bs.inclusion.map f) := ‹IsProper sX›
  have : GeometricallyIrreducible (Bs.inclusion.map f) := ‹GeometricallyIrreducible sX›
  have : IsProjectiveVariety k (Bs.inclusion.map f) := ‹IsProjectiveVariety k sX›
  have hσ' : σ ≫ Bs.inclusion.map f = 𝟙 _ := hσ
  have hg' : genus (Bs.inclusion.map f) = 1 := hg
  have := Stacks.RigidifiedPicard.isRepresentable_picardFunctor_of_isSepClosed k Bs hX hk f
    (isProjectiveMorphism_of_isProper_of_isCurve k sX)
  have := isAbelianVariety_jacobian Bs hX hk f σ hσ'
  have hiso : IsIso (abelJacobi Bs hX hk f σ hσ') :=
    Abel.isIso_abelJacobi_of_genus_eq_one Bs hX hk f σ hσ' hg'
  have hisoL : IsIso (abelJacobi Bs hX hk f σ hσ').left := inferInstance
  have hw : (abelJacobi Bs hX hk f σ hσ').left ≫ (jacobianGrp Bs hX hk f σ hσ').X.hom = sX :=
    Over.w (abelJacobi Bs hX hk f σ hσ')
  have hpt : σ ≫ (abelJacobi Bs hX hk f σ hσ').left =
      (η[(jacobianGrp Bs hX hk f σ hσ').X]).left := by
    have h := congrArg CommaMorphism.left (Abel.basePtO_comp_abelJacobi Bs hX hk f σ hσ' hg')
    calc σ ≫ (abelJacobi Bs hX hk f σ hσ').left
        = (Abel.basePtO Bs hX hk f σ hσ').left ≫ (abelJacobi Bs hX hk f σ hσ').left := by
          rw [Abel.basePtO_left]
      _ = _ := h
  -- the dimension
  have hdim : abelianVarietyDimension (jacobianGrp Bs hX hk f σ hσ').X = 1 := by
    have : SmoothOfRelativeDimension (genus (Bs.inclusion.map f))
        (jacobianGrp Bs hX hk f σ hσ').X.hom :=
      smoothOfRelativeDimension_picardSchemeDegreeComponent Bs hX hk f σ hσ' 0
    have : Nonempty (jacobianGrp Bs hX hk f σ hσ').X.left :=
      ⟨(η[(jacobianGrp Bs hX hk f σ hσ').X]).left (IsLocalRing.closedPoint k)⟩
    have h1 := topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field
      (genus (Bs.inclusion.map f)) (jacobianGrp Bs hX hk f σ hσ').X.hom
    have h2 := Stacks.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension
      (jacobianGrp Bs hX hk f σ hσ').X
    rw [h1, hg'] at h2
    exact_mod_cast h2.symm
  let e : (jacobianGrp Bs hX hk f σ hσ').X.left ≅ X :=
    (asIso (abelJacobi Bs hX hk f σ hσ').left).symm
  have he : e.hom ≫ sX = (jacobianGrp Bs hX hk f σ hσ').X.hom := by
    show inv (abelJacobi Bs hX hk f σ hσ').left ≫ sX = _
    rw [IsIso.inv_comp_eq]
    exact hw.symm
  have heη : (η[(jacobianGrp Bs hX hk f σ hσ').X]).left ≫ e.hom = σ := by
    show _ ≫ inv (abelJacobi Bs hX hk f σ hσ').left = σ
    rw [← hpt, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  let b := imPt sX σ hσ incl hι
  let φ : (jacobianGrp Bs hX hk f σ hσ').X ⟶ B :=
    Over.homMk (e.hom ≫ incl ≫ (transl b⁻¹).left) (by
      rw [Category.assoc, Category.assoc, transl_left_comp_hom, hι, he])
  have hφ : η[(jacobianGrp Bs hX hk f σ hσ').X] ≫ φ = η[B] := by
    ext1
    rw [Over.comp_left]
    show (η[(jacobianGrp Bs hX hk f σ hσ').X]).left ≫ e.hom ≫ incl ≫ (transl b⁻¹).left = _
    rw [← Category.assoc, heη, ← pt_comp_transl_inv b, Over.comp_left]
    rfl
  exact ⟨(jacobianGrp Bs hX hk f σ hσ').X, inferInstance, inferInstance, e, he, heη, hdim, φ,
    isMonHom_of_pointed' φ hφ, rfl⟩

end RamanujanWeil.Arith.Deuring.Geom.G7.H4

