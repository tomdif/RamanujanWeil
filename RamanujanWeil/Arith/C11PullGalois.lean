import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.Galois
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor

/-!
# C11 — Galois isomorphisms of a pulled-back descent datum

For an automorphism `τ_X` of the cover commuting with the twists and covering `τ_Y`,
`galoisIso (pull D) σ = A ≫ τ_X^*(galoisIso D σ) ≫ B_σ` (`galoisIso_pullFunctor_hom`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Descent Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.DescentData

universe v u

noncomputable section

namespace RamanujanWeil.C11

variable {G : Type v} [Group G] {X Y : Scheme.{u}} {f : X ⟶ Y} {a : Gᵐᵒᵖ →* Aut (Over.mk f)}

/-- The pull functor along an equivariant square `τX ≫ f = f ≫ τY`. -/
abbrev pullD (τX : X ⟶ X) (τY : Y ⟶ Y) (w : τX ≫ f = f ≫ τY) :
    modulePullbackPseudofunctor.DescentData (galoisFamily f) ⥤
      modulePullbackPseudofunctor.DescentData (galoisFamily f) :=
  pullFunctor modulePullbackPseudofunctor (f := galoisFamily f) (f' := galoisFamily f)
    (p := τY) (α := id) (p' := fun _ => τX) (fun _ => w)

set_option maxHeartbeats 1600000 in
theorem galoisIso_pullD_hom (τX : X ⟶ X) (τY : Y ⟶ Y) (w : τX ≫ f = f ≫ τY)
    (D : modulePullbackPseudofunctor.DescentData (galoisFamily f)) (σ : G)
    (hc : τX ≫ GaloisDescentData.twist G f a σ = GaloisDescentData.twist G f a σ ≫ τX) :
    (galoisIso (G := G) (a := a) ((pullD τX τY w).obj D) σ).hom =
      ((Scheme.Modules.pullbackId X).app _).inv ≫
        (modulePullbackPseudofunctor.mapComp τX.op.toLoc (𝟙 X).op.toLoc).inv.toNatTrans.app _ ≫
        (modulePullbackPseudofunctor.mapComp' (𝟙 X).op.toLoc τX.op.toLoc (𝟙 X ≫ τX).op.toLoc
          (by simp)).hom.toNatTrans.app _ ≫
        (modulePullbackPseudofunctor.map τX.op.toLoc).toFunctor.map
          (D.hom f (i₁ := PUnit.unit) (i₂ := PUnit.unit) (𝟙 X) (GaloisDescentData.twist G f a σ)
            (by simp) (GaloisDescentData.twist_comp G f a σ)) ≫
        (modulePullbackPseudofunctor.mapComp' (GaloisDescentData.twist G f a σ).op.toLoc
          τX.op.toLoc (GaloisDescentData.twist G f a σ ≫ τX).op.toLoc
          (by rw [← hc]; simp)).inv.toNatTrans.app _ ≫
        (modulePullbackPseudofunctor.mapComp τX.op.toLoc
          (GaloisDescentData.twist G f a σ).op.toLoc).hom.toNatTrans.app _ := by
  have key := D.pullHom_hom τX f (f ≫ τY) w (i₁ := PUnit.unit) (i₂ := PUnit.unit) (𝟙 X)
    (GaloisDescentData.twist G f a σ) (by simp)
    (GaloisDescentData.twist_comp G f a σ) (𝟙 X ≫ τX) (GaloisDescentData.twist G f a σ ≫ τX)
    (by simp) hc
  change ((Scheme.Modules.pullbackId X).app _).inv ≫
      pullFunctorObjHom (fun _ => w) D f (𝟙 X) (GaloisDescentData.twist G f a σ) (by simp)
        (GaloisDescentData.twist_comp G f a σ) = _
  rw [pullFunctorObjHom, ← key]
  unfold CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom
  try simp only [Category.assoc]
  rfl

end RamanujanWeil.C11
