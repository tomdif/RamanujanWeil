import RamanujanWeil.Arith.C11PullGalois
import RamanujanWeil.Arith.B7S1a

/-!
# C12 — unit coherence; the pulled-back Galois isomorphism in `pullbackComp` form

`galoisIso_pullD_hom'`: `galoisIso (pull D) σ = τ^*(galoisIso D σ) ≫ B_σ`,
`B_σ = pullbackComp(τ,t_σ) ≫ pullbackCongr(hc) ≫ pullbackComp(t_σ,τ)⁻¹`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Descent Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.DescentData

universe v u

noncomputable section

namespace RamanujanWeil.C11

/-- The inverse comparison `mapComp'` in terms of `pullbackComp`. -/
lemma mapComp'_inv_app' {X₁ X₂ X₃ : Scheme.{u}} (p : X₂ ⟶ X₃) (q : X₁ ⟶ X₂)
    (r : X₁ ⟶ X₃) (h : q ≫ p = r) (M : X₃.Modules) :
    (modulePullbackPseudofunctor.{u}.mapComp' p.op.toLoc q.op.toLoc r.op.toLoc
        (by simp [← h])).inv.toNatTrans.app M =
      ((Scheme.Modules.pullbackComp q p).hom ≫ (Scheme.Modules.pullbackCongr h).hom).app M := by
  subst h; rfl

/-- **Unit coherence** (pure `pullbackComp` form). -/
lemma unitA_pure {X : Scheme.{u}} (τ : X ⟶ X) (M : X.Modules) (h : τ ≫ 𝟙 X = 𝟙 X ≫ τ) :
    (Scheme.Modules.pullbackId X).inv.app ((Scheme.Modules.pullback τ).obj M) ≫
      (Scheme.Modules.pullbackComp (𝟙 X) τ).hom.app M ≫
      (Scheme.Modules.pullbackCongr (rfl : 𝟙 X ≫ τ = 𝟙 X ≫ τ)).hom.app M ≫
      (Scheme.Modules.pullbackCongr h).inv.app M ≫
      (Scheme.Modules.pullbackComp τ (𝟙 X)).inv.app M =
    (Scheme.Modules.pullback τ).map ((Scheme.Modules.pullbackId X).inv.app M) := by
  have r1 : (Scheme.Modules.pullbackComp (𝟙 X) τ).inv.app M ≫
      (Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback τ).obj M) =
        eqToHom (by simp) := by
    have := congrArg (fun t => NatTrans.app t M)
      (Scheme.Modules.pseudofunctor_right_unitality (f := τ))
    simpa using this
  have l1 : (Scheme.Modules.pullbackComp τ (𝟙 X)).inv.app M ≫
      (Scheme.Modules.pullback τ).map ((Scheme.Modules.pullbackId X).hom.app M) =
        eqToHom (by simp) := by
    have := congrArg (fun t => NatTrans.app t M)
      (Scheme.Modules.pseudofunctor_left_unitality (f := τ))
    simpa using this
  have r2 : (Scheme.Modules.pullbackId X).inv.app ((Scheme.Modules.pullback τ).obj M) ≫
      (Scheme.Modules.pullbackComp (𝟙 X) τ).hom.app M = eqToHom (by simp) := by
    rw [← cancel_epi ((Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback τ).obj M)),
      ← Category.assoc, Iso.hom_inv_id_app]
    refine (Category.id_comp _).trans ?_
    rw [← cancel_epi ((Scheme.Modules.pullbackComp (𝟙 X) τ).inv.app M), Iso.inv_hom_id_app,
      ← Category.assoc, r1, eqToHom_trans, eqToHom_refl]
  have l2 : (Scheme.Modules.pullbackComp τ (𝟙 X)).inv.app M =
      eqToHom (by simp) ≫ (Scheme.Modules.pullback τ).map ((Scheme.Modules.pullbackId X).inv.app M) := by
    rw [← reassoc_of% l1, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    exact (Category.comp_id ((Scheme.Modules.pullbackComp τ (𝟙 X)).inv.app M)).symm
  rw [reassoc_of% r2, l2]
  simp [Scheme.Modules.pullbackCongr]

variable {G : Type v} [Group G] {X Y : Scheme.{u}} {f : X ⟶ Y} {a : Gᵐᵒᵖ →* Aut (Over.mk f)}

/-- Pure rearrangement used by `galoisIso_pullD_hom'`. -/
lemma rearrange {X : Scheme.{u}} (τ t : X ⟶ X) (M : X.Modules) (h1 : τ ≫ 𝟙 X = 𝟙 X ≫ τ)
    (hc : τ ≫ t = t ≫ τ)
    (φ : (Scheme.Modules.pullback (𝟙 X)).obj M ⟶ (Scheme.Modules.pullback t).obj M) :
    (Scheme.Modules.pullbackId X).inv.app ((Scheme.Modules.pullback τ).obj M) ≫
      ((Scheme.Modules.pullbackComp (𝟙 X) τ).hom ≫
        (Scheme.Modules.pullbackCongr (rfl : 𝟙 X ≫ τ = 𝟙 X ≫ τ)).hom).app M ≫
      ((Scheme.Modules.pullbackCongr h1).inv ≫ (Scheme.Modules.pullbackComp τ (𝟙 X)).inv).app M ≫
      (Scheme.Modules.pullback τ).map φ ≫
      ((Scheme.Modules.pullbackComp τ t).hom ≫ (Scheme.Modules.pullbackCongr hc).hom).app M ≫
      ((Scheme.Modules.pullbackCongr (rfl : t ≫ τ = t ≫ τ)).inv ≫
        (Scheme.Modules.pullbackComp t τ).inv).app M =
    (Scheme.Modules.pullback τ).map ((Scheme.Modules.pullbackId X).inv.app M ≫ φ) ≫
      (Scheme.Modules.pullbackComp τ t).hom.app M ≫ (Scheme.Modules.pullbackCongr hc).hom.app M ≫
      (Scheme.Modules.pullbackComp t τ).inv.app M := by
  have e := unitA_pure τ M h1
  simp only [NatTrans.comp_app, Category.assoc, Functor.map_comp]
  rw [← reassoc_of% e]
  simp [Scheme.Modules.pullbackCongr]

set_option maxHeartbeats 1600000 in
/-- **The pulled-back Galois isomorphism**, `pullbackComp` form. -/
theorem galoisIso_pullD_hom' (τX : X ⟶ X) (τY : Y ⟶ Y) (w : τX ≫ f = f ≫ τY)
    (D : modulePullbackPseudofunctor.DescentData (galoisFamily f)) (σ : G)
    (hc : τX ≫ GaloisDescentData.twist G f a σ = GaloisDescentData.twist G f a σ ≫ τX) :
    (galoisIso (G := G) (a := a) ((pullD τX τY w).obj D) σ).hom =
      (Scheme.Modules.pullback τX).map (galoisIso (G := G) (a := a) D σ).hom ≫
        (Scheme.Modules.pullbackComp τX (GaloisDescentData.twist G f a σ)).hom.app (D.obj PUnit.unit) ≫
        (Scheme.Modules.pullbackCongr hc).hom.app (D.obj PUnit.unit) ≫
        (Scheme.Modules.pullbackComp (GaloisDescentData.twist G f a σ) τX).inv.app (D.obj PUnit.unit) := by
  have h1 : τX ≫ 𝟙 X = 𝟙 X ≫ τX := by simp
  have hA : (modulePullbackPseudofunctor.mapComp τX.op.toLoc (𝟙 X).op.toLoc).inv.toNatTrans.app
      (D.obj PUnit.unit) = ((Scheme.Modules.pullbackComp (𝟙 X) τX).hom ≫
        (Scheme.Modules.pullbackCongr (rfl : 𝟙 X ≫ τX = 𝟙 X ≫ τX)).hom).app (D.obj PUnit.unit) := by
    rw [← mapComp'_eq_mapComp]; exact mapComp'_inv_app' τX (𝟙 X) _ rfl _
  have hB : (modulePullbackPseudofunctor.mapComp' (𝟙 X).op.toLoc τX.op.toLoc (𝟙 X ≫ τX).op.toLoc
      (by simp)).hom.toNatTrans.app (D.obj PUnit.unit) =
        ((Scheme.Modules.pullbackCongr h1).inv ≫ (Scheme.Modules.pullbackComp τX (𝟙 X)).inv).app
          (D.obj PUnit.unit) :=
    RamanujanWeil.B6.galoisMapComp'_hom_app' (𝟙 X) τX (𝟙 X ≫ τX) h1 _
  have hC : (modulePullbackPseudofunctor.mapComp' (GaloisDescentData.twist G f a σ).op.toLoc
      τX.op.toLoc (GaloisDescentData.twist G f a σ ≫ τX).op.toLoc
      (by rw [← hc]; simp)).inv.toNatTrans.app (D.obj PUnit.unit) =
        ((Scheme.Modules.pullbackComp τX (GaloisDescentData.twist G f a σ)).hom ≫
          (Scheme.Modules.pullbackCongr hc).hom).app (D.obj PUnit.unit) :=
    mapComp'_inv_app' _ τX _ hc _
  have hD : (modulePullbackPseudofunctor.mapComp τX.op.toLoc
      (GaloisDescentData.twist G f a σ).op.toLoc).hom.toNatTrans.app (D.obj PUnit.unit) =
        ((Scheme.Modules.pullbackCongr (rfl : GaloisDescentData.twist G f a σ ≫ τX =
            GaloisDescentData.twist G f a σ ≫ τX)).inv ≫
          (Scheme.Modules.pullbackComp (GaloisDescentData.twist G f a σ) τX).inv).app
            (D.obj PUnit.unit) := by
    rw [← mapComp'_eq_mapComp]; exact RamanujanWeil.B6.galoisMapComp'_hom_app' τX _ _ rfl _
  rw [galoisIso_pullD_hom τX τY w D σ hc, hA, hB, hC, hD]
  exact rearrange τX _ (D.obj PUnit.unit) h1 hc _

end RamanujanWeil.C11
