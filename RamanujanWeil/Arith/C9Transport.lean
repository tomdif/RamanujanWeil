import RamanujanWeil.Arith.LevelDescentSections

/-!
# C9 — transport of Galois descent data along a module isomorphism

`transportData E e`: the datum `E` moved to a module `P` along `e : E.module ≅ P`
(`φ'_σ = e⁻¹ ≫ φ_σ ≫ t_σ^* e`); `transportIso : E ≅ transportData E e`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Descent

universe v u

noncomputable section

namespace RamanujanWeil.C9

variable {G : Type v} [Group G] {X Y : Scheme.{u}} (f : X ⟶ Y) (a : Gᵐᵒᵖ →* Aut (Over.mk f))

/-- **Transport of a descent datum.** -/
def transportData (E : GaloisDescentData G f a) {P : X.Modules} (hP : P.IsQuasicoherent)
    (e : E.module ≅ P) : GaloisDescentData G f a where
  module := P
  isQuasicoherent := hP
  φ σ := e.symm ≪≫ E.φ σ ≪≫ (Scheme.Modules.pullback (GaloisDescentData.twist G f a σ)).mapIso e
  cocycle σ τ := by
    rw [E.cocycle σ τ]
    ext1
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc, Iso.app_hom,
      Functor.map_comp, Functor.mapIso_inv, Iso.map_hom_inv_id_assoc]
    congr 3
    exact ((GaloisDescentData.pullbackMulIso G f a σ τ).hom.naturality e.hom).symm

/-- `E ≅ transportData E e`. -/
def transportIso (E : GaloisDescentData G f a) {P : X.Modules} (hP : P.IsQuasicoherent)
    (e : E.module ≅ P) : E ≅ transportData f a E hP e where
  hom := ⟨e.hom, fun σ => by
    change (E.φ σ).hom ≫ _ = e.hom ≫ (e.inv ≫ (E.φ σ).hom ≫ _)
    rw [Iso.hom_inv_id_assoc]; rfl⟩
  inv := ⟨e.inv, fun σ => by
    have h : ((E.φ σ).hom ≫ (Scheme.Modules.pullback (GaloisDescentData.twist G f a σ)).map e.hom) ≫
        (Scheme.Modules.pullback (GaloisDescentData.twist G f a σ)).map e.inv = (E.φ σ).hom := by
      rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
    exact congrArg (e.inv ≫ ·) h⟩
  hom_inv_id := by apply GaloisDescentData.Hom.ext; exact e.hom_inv_id
  inv_hom_id := by apply GaloisDescentData.Hom.ext; exact e.inv_hom_id

end RamanujanWeil.C9

