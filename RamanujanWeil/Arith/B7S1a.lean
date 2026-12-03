import RamanujanWeil.Arith.B7Kunneth
import RamanujanWeil.Arith.LevelDescentSections

/-!
# B7 — the canonical Galois isomorphisms on pulled-back sections

For the canonical descent datum of a module `M` along `f`, the Galois isomorphism `φ_σ` sends the
pulled-back section `f^* t` to `σ^*(f^* t)` (`galoisIso_canonical_mpu`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace RamanujanWeil.B6

open Stacks.Tag01VSPullbackTensor Stacks.Descent Stacks.Descent.GaloisDescentData

/-- `pullbackId` on pulled-back sections. -/
theorem pullbackId_hom_mpu (X : Scheme.{u}) (M : X.Modules) (s : Γ(M, ⊤)) :
    Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId X).hom.app M) ⊤ (mpu (𝟙 X) M s) = s := by
  have h := CategoryTheory.unit_conjugateEquiv (Adjunction.id (C := X.Modules))
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)) (Scheme.Modules.pullbackId X).hom M
  rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at h
  have h' : (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).unit.app M ≫
      (Scheme.Modules.pushforward (𝟙 X)).map ((Scheme.Modules.pullbackId X).hom.app M) = 𝟙 _ :=
    h.symm.trans ((Category.id_comp _).trans rfl)
  exact ConcreteCategory.congr_hom (congrArg (fun φ => Scheme.Modules.Hom.app φ ⊤) h') s

theorem pullbackId_inv_mpu (X : Scheme.{u}) (M : X.Modules) (s : Γ(M, ⊤)) :
    Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId X).inv.app M) ⊤ s = mpu (𝟙 X) M s := by
  conv_lhs => rw [← pullbackId_hom_mpu X M s]
  change Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId X).hom.app M ≫
    (Scheme.Modules.pullbackId X).inv.app M) ⊤ _ = _
  rw [Iso.hom_inv_id_app]
  rfl

variable {G : Type*} [Group G] {X Y : Scheme.{u}} (f : X ⟶ Y)
  (a : Gᵐᵒᵖ →* Aut (Over.mk f))

set_option maxHeartbeats 1000000 in
/-- `(mapComp' p q r).inv` on pulled-back sections, for `q ≫ p = r`. -/
theorem mapComp'_inv_mpu {X₁ X₂ X₃ : Scheme.{u}} (p : X₂ ⟶ X₃) (q : X₁ ⟶ X₂) (r : X₁ ⟶ X₃)
    (h : q ≫ p = r) (M : X₃.Modules) (t : Γ(M, ⊤)) :
    Scheme.Modules.Hom.app ((modulePullbackPseudofunctor.mapComp' p.op.toLoc q.op.toLoc
        r.op.toLoc (by simp [← h])).inv.toNatTrans.app M) ⊤
      (mpu q ((Scheme.Modules.pullback p).obj M) (mpu p M t)) = mpu r M t := by
  rw [galoisMapComp'_inv_app p q r h M]
  have e1 := pullbackComp_hom_mpu q p M t
  have e2 := pullbackCongr_hom_mpu h M t
  exact (congrArg (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr h).hom.app M) ⊤) e1).trans e2

set_option maxHeartbeats 1000000 in
/-- `(mapComp' p q r).hom` on pulled-back sections, for `q ≫ p = r`. -/
theorem mapComp'_hom_mpu {X₁ X₂ X₃ : Scheme.{u}} (p : X₂ ⟶ X₃) (q : X₁ ⟶ X₂) (r : X₁ ⟶ X₃)
    (h : q ≫ p = r) (M : X₃.Modules) (t : Γ(M, ⊤)) :
    Scheme.Modules.Hom.app ((modulePullbackPseudofunctor.mapComp' p.op.toLoc q.op.toLoc
        r.op.toLoc (by simp [← h])).hom.toNatTrans.app M) ⊤ (mpu r M t) =
      mpu q ((Scheme.Modules.pullback p).obj M) (mpu p M t) := by
  rw [← mapComp'_inv_mpu p q r h M t]
  have e := congrArg (fun φ => Scheme.Modules.Hom.app (φ.toNatTrans.app M) ⊤)
    (modulePullbackPseudofunctor.mapComp' p.op.toLoc q.op.toLoc r.op.toLoc
      (by simp [← h])).inv_hom_id
  exact ConcreteCategory.congr_hom e _

/-- The forward comparison `mapComp'` in terms of `pullbackComp`. -/
lemma galoisMapComp'_hom_app' {X₁ X₂ X₃ : Scheme.{u}} (p : X₂ ⟶ X₃) (q : X₁ ⟶ X₂)
    (r : X₁ ⟶ X₃) (h : q ≫ p = r) (M : X₃.Modules) :
    (modulePullbackPseudofunctor.{u}.mapComp' p.op.toLoc q.op.toLoc r.op.toLoc
        (by simp [← h])).hom.toNatTrans.app M =
      ((Scheme.Modules.pullbackCongr h).inv ≫ (Scheme.Modules.pullbackComp q p).inv).app M := by
  subst h; rfl

/-- The explicit composite on pulled-back sections (pure module statement). -/
theorem chain_mpu (σ : X ⟶ X) (hσ : σ ≫ f = f) (M : Y.Modules) (t : Γ(M, ⊤)) :
    Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId X).inv.app ((Scheme.Modules.pullback f).obj M) ≫
      (((Scheme.Modules.pullbackComp (𝟙 X) f).hom ≫
          (Scheme.Modules.pullbackCongr (Category.id_comp f)).hom).app M ≫
        ((Scheme.Modules.pullbackCongr hσ).inv ≫ (Scheme.Modules.pullbackComp σ f).inv).app M))
      ⊤ (mpu f M t) = mpu σ ((Scheme.Modules.pullback f).obj M) (mpu f M t) := by
  rw [NatTrans.comp_app, NatTrans.comp_app]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [pullbackId_inv_mpu, pullbackComp_hom_mpu, pullbackCongr_hom_mpu]
  have e := pullbackCongr_hom_mpu hσ.symm M t
  rw [show (Scheme.Modules.pullbackCongr hσ).inv.app M =
    (Scheme.Modules.pullbackCongr hσ.symm).hom.app M from rfl, e]
  exact modulesPullbackUnit_pullbackComp_inv σ f M ⊤ t

set_option maxHeartbeats 2000000 in
/-- **The canonical Galois isomorphisms on pulled-back sections.** -/
theorem canonical_φ_mpu (M : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory)
    (σ : G) (t : Γ(M.obj, ⊤)) :
    Scheme.Modules.Hom.app
        (((canonicalDescentFunctor (galoisFamily f) ⋙ galoisDescentFunctor G f a).obj M).φ σ).hom ⊤
        (mpu f M.obj t) =
      mpu (twist G f a σ) ((Scheme.Modules.pullback f).obj M.obj) (mpu f M.obj t) := by
  have hφ : (((canonicalDescentFunctor (galoisFamily f) ⋙ galoisDescentFunctor G f a).obj M).φ
      σ).hom = (Scheme.Modules.pullbackId X).inv.app ((Scheme.Modules.pullback f).obj M.obj) ≫
      (((Scheme.Modules.pullbackComp (𝟙 X) f).hom ≫
          (Scheme.Modules.pullbackCongr (Category.id_comp f)).hom).app M.obj ≫
        ((Scheme.Modules.pullbackCongr (twist_comp G f a σ)).inv ≫
          (Scheme.Modules.pullbackComp (twist G f a σ) f).inv).app M.obj) := by
    change (Scheme.Modules.pullbackId X).inv.app ((Scheme.Modules.pullback f).obj M.obj) ≫
      ((modulePullbackPseudofunctor.mapComp' f.op.toLoc (𝟙 X).op.toLoc f.op.toLoc
        (by simp)).inv.toNatTrans.app M.obj ≫
      (modulePullbackPseudofunctor.mapComp' f.op.toLoc (twist G f a σ).op.toLoc f.op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, twist_comp])).hom.toNatTrans.app M.obj) = _
    rw [galoisMapComp'_inv_app f (𝟙 X) f (Category.id_comp f) M.obj,
      galoisMapComp'_hom_app' f (twist G f a σ) f (twist_comp G f a σ) M.obj]
    rfl
  rw [hφ]
  exact chain_mpu f (twist G f a σ) (twist_comp G f a σ) M.obj t

end RamanujanWeil.B6

