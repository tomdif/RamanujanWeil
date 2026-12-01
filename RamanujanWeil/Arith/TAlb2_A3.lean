import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.Representability
import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.Jacobian

/-!
# Leaf A3 (ThetaAlbanese): a proper scheme over `k` as an object of a big fppf site

Let `S` be a big fppf site containing `Spec k` and `B` a proper scheme over `k`.

* `contains_left`: `S` contains `B.left` (`contains_of_isProper`).
* `siteOver S hk B`: `B` as an object of the big fppf category over `Spec k`.
* `siteOverIso S hk B`: `(Over.post S.inclusion).obj (siteOver S hk B) ≅ B`.
* `siteObj`: the packaged `Σ'` form.

If `B` is a group object:

* `siteGrpObj`: the group structure on `siteOver S hk B` (pulled back along the fully faithful
  finite-product-preserving comparison functor), with the same instances as `jacobianGrp`.
* `siteGrp S hk B : Grp (Over (Spec k))`: its image under `(Over.post S.inclusion).mapGrp`
  (the same shape as `jacobianGrp`).
* `isMonHom_siteGrpIso`: the comparison `(siteGrp S hk B).X ≅ B` is a group homomorphism.
* `isAbelianVariety_siteGrp`: `(siteGrp S hk B).X` is an abelian variety if `B` is.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry MonObj
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.TAlb2

variable {k : Type u} [Field k] (S : BigFppfSite.{u}) (hk : S.Contains (Spec (.of k)))

include hk in
/-- **A proper scheme over `k` lies in the site.** -/
theorem contains_left (B : Over (Spec (.of k))) [IsProper B.hom] : S.Contains B.left :=
  Stacks.PicardFunctor.contains_of_isProper S hk B.hom

/-- **`B` as an object of the big fppf category over `Spec k`.** -/
def siteOver (B : Over (Spec (.of k))) [IsProper B.hom] : BigFppfOver S (Spec (.of k)) hk :=
  Over.mk (ObjectProperty.homMk (X := S.obj (contains_left S hk B)) (Y := S.obj hk) B.hom)

/-- The structure morphism of the image of `siteOver` is that of `B`. -/
theorem siteOver_post_hom (B : Over (Spec (.of k))) [IsProper B.hom] :
    ((Over.post (X := S.obj hk) S.inclusion).obj (siteOver S hk B)).hom = B.hom :=
  rfl

/-- **The comparison isomorphism** `(Over.post S.inclusion).obj (siteOver S hk B) ≅ B`. -/
def siteOverIso (B : Over (Spec (.of k))) [IsProper B.hom] :
    (Over.post (X := S.obj hk) S.inclusion).obj (siteOver S hk B) ≅ B :=
  Over.isoMk (Iso.refl _) ((Category.id_comp B.hom).trans (siteOver_post_hom S hk B).symm)

@[simp] theorem siteOverIso_hom_left (B : Over (Spec (.of k))) [IsProper B.hom] :
    (siteOverIso S hk B).hom.left = 𝟙 _ := rfl

/-- **Leaf A3 (`siteObjB`)**: `B` as an object of the fppf site, in the packaged form. -/
def siteObj (B : Over (Spec (.of k))) [IsProper B.hom] :
    Σ' (_ : S.Contains B.left) (Bs : BigFppfOver S (Spec (.of k)) hk),
      ((Over.post (X := S.obj hk) S.inclusion).obj Bs ≅ B) :=
  ⟨contains_left S hk B, siteOver S hk B, siteOverIso S hk B⟩

/-! ### Group structure -/

section Grp

/-- The cartesian monoidal structure on the big fppf slice used by `jacobianGrp`
(`CartesianMonoidalCategory.ofHasFiniteProducts`), restricted to the slice so that it does not
compete with the instance on `Over (Spec k)`. -/
abbrev siteCart : CartesianMonoidalCategory (BigFppfOver S (Spec (.of k)) hk) :=
  CartesianMonoidalCategory.ofHasFiniteProducts

attribute [local instance] siteCart Functor.Monoidal.ofChosenFiniteProducts

variable (B : Over (Spec (.of k))) [IsProper B.hom] [GrpObj B]

/-- The group structure on `(Over.post S.inclusion).obj (siteOver S hk B)` transported from `B`. -/
abbrev postGrpObj : GrpObj ((Over.post (X := S.obj hk) S.inclusion).obj (siteOver S hk B)) :=
  .ofIso (siteOverIso S hk B).symm

/-- **The group structure on `B` in the site**, pulled back along the fully faithful
comparison functor. -/
@[instance_reducible]
def siteGrpObj : GrpObj (siteOver S hk B) :=
  haveI := preservesFiniteProducts_overPost_bigFppfInclusion S (Spec (.of k)) hk
  letI := postGrpObj S hk B
  (fullyFaithful_overPost_bigFppfInclusion S (Spec (.of k)) hk).grpObj _

/-- **`B` as a group object over `k`, through the site** (same shape as `jacobianGrp`). -/
def siteGrp : Grp (Over (Spec (.of k))) :=
  haveI := preservesFiniteProducts_overPost_bigFppfInclusion S (Spec (.of k)) hk
  letI := siteGrpObj S hk B
  (Over.post S.inclusion).mapGrp.obj (Grp.mk (siteOver S hk B))

/-- The comparison isomorphism `(siteGrp S hk B).X ≅ B`. -/
def siteGrpIso : (siteGrp S hk B).X ≅ B := siteOverIso S hk B

/-- **The comparison isomorphism is a group homomorphism.** -/
theorem isMonHom_siteGrpIso : IsMonHom (siteGrpIso S hk B).hom := by
  have := preservesFiniteProducts_overPost_bigFppfInclusion S (Spec (.of k)) hk
  let F := Over.post (X := S.obj hk) S.inclusion
  let hF := fullyFaithful_overPost_bigFppfInclusion S (Spec (.of k)) hk
  let e := siteOverIso S hk B
  constructor
  · change (Functor.LaxMonoidal.ε F ≫ F.map (hF.preimage
        (Functor.OplaxMonoidal.η F ≫ (η[B] ≫ e.inv)))) ≫ e.hom = η[B]
    rw [hF.map_preimage]
    simp only [Category.assoc, Functor.Monoidal.ε_η_assoc, Iso.inv_hom_id, Category.comp_id]
  · change (Functor.LaxMonoidal.μ F _ _ ≫ F.map (hF.preimage
        (Functor.OplaxMonoidal.δ F _ _ ≫ ((e.hom ⊗ₘ e.hom) ≫ μ[B] ≫ e.inv)))) ≫ e.hom =
        (e.hom ⊗ₘ e.hom) ≫ μ[B]
    rw [hF.map_preimage]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Iso.inv_hom_id, Category.comp_id]

theorem siteGrp_X_hom : (siteGrp S hk B).X.hom = B.hom := rfl

/-- **`B` through the site is an abelian variety if `B` is.** -/
theorem isAbelianVariety_siteGrp (hB : AlgebraicGeometry.IsAbelianVariety k B) :
    AlgebraicGeometry.IsAbelianVariety k (siteGrp S hk B).X := by
  have h1 : IsProperVariety k (siteGrp S hk B).X.hom := by
    rw [siteGrp_X_hom]; exact hB.toIsProperVariety
  have h2 : GeometricallyIntegral (siteGrp S hk B).X.hom := by
    rw [siteGrp_X_hom]; exact hB.toGeometricallyIntegral
  exact { toIsProperVariety := h1, toGeometricallyIntegral := h2 }

end Grp

end RamanujanWeil.Arith.TAlb2

