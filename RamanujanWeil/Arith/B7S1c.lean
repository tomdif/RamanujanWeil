import RamanujanWeil.Arith.B7S1b
import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Basic

/-!
# B7 — sections of a descended module are the invariant sections (S1, generic)

For a Galois cover `f : X ⟶ Y`, a quasi-coherent `N` on `Y` and an isomorphism of Galois descent
data `ε : descF N ≅ E`, the map `Ψ s := ε(f^* s)` from `Γ(Y, N)` to `Γ(X, E)` is injective, and
its image is the set of sections `t` with `φ_σ t = σ^* t` for all `σ`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace RamanujanWeil.B6

open Stacks.Descent Stacks.Descent.GaloisDescentData RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois

variable {G : Type v} [Group G] [Finite G] {X Y : Scheme.{u}} (f : X ⟶ Y)
  [IsFinite f] [Etale f] [Surjective f] (a : Gᵐᵒᵖ →* Aut (Over.mk f))
  [IsIso (galoisCoverComparison f a)]
  (N : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory)
  (E : GaloisDescentData G f a) (ε : (descF f a).obj N ≅ E)

/-- `Ψ s := ε(f^* s)`. -/
noncomputable abbrev Ψ (s : Γ(N.obj, ⊤)) : Γ(E.module, ⊤) :=
  Scheme.Modules.Hom.app ε.hom.hom ⊤ (mpu f N.obj s)

/-- The structure sheaf as a quasi-coherent object. -/
noncomputable abbrev unitQ : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory :=
  ⟨SheafOfModules.unit Y.ringCatSheaf, inferInstance⟩

/-- The unit section of `𝒪_Y`. -/
abbrev oneU : Γ((unitQ (Y := Y)).obj, ⊤) := (1 : Y.ringCatSheaf.obj.obj (op ⊤))

/-- **Invariance of the image.** -/
theorem Ψ_invariant (s : Γ(N.obj, ⊤)) (σ : G) :
    Scheme.Modules.Hom.app (E.φ σ).hom ⊤ (Ψ f a N E ε s) =
      mpu (twist G f a σ) E.module (Ψ f a N E ε s) := by
  have hc := congrArg (fun φ => Scheme.Modules.Hom.app φ ⊤ (mpu f N.obj s)) (ε.hom.comm σ)
  exact hc.symm.trans ((congrArg (Scheme.Modules.Hom.app
    ((Scheme.Modules.pullback (twist G f a σ)).map ε.hom.hom) ⊤)
      (canonical_φ_mpu f a N σ s)).trans (pullback_map_mpu _ _ _))

omit [IsFinite f] [Etale f] [Surjective f] [IsIso (galoisCoverComparison f a)] in
theorem descF_map_mpu {M M' : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory}
    (g : M ⟶ M') (t : Γ(M.obj, ⊤)) :
    Scheme.Modules.Hom.app ((descF f a).map g).hom ⊤ (mpu f M.obj t) =
      mpu f M'.obj (Scheme.Modules.Hom.app g.hom ⊤ t) :=
  pullback_map_mpu f g.hom t

/-- **`Ψ` is injective.** -/
theorem Ψ_injective : Function.Injective (Ψ f a N E ε) := by
  intro s s' h
  obtain ⟨g, rfl⟩ := (eval_one_bijective Y N.obj).2 s
  obtain ⟨g', rfl⟩ := (eval_one_bijective Y N.obj).2 s'
  have key : ((descF f a).map (ObjectProperty.homMk g : unitQ ⟶ N) ≫ ε.hom).hom =
      ((descF f a).map (ObjectProperty.homMk g' : unitQ ⟶ N) ≫ ε.hom).hom := by
    apply (eval_pullUnit_bijective f E.module).1
    refine Eq.trans ?_ (h.trans ?_)
    · exact congrArg (Scheme.Modules.Hom.app ε.hom.hom ⊤)
        (descF_map_mpu f a (ObjectProperty.homMk g : unitQ ⟶ N) oneU)
    · exact (congrArg (Scheme.Modules.Hom.app ε.hom.hom ⊤)
        (descF_map_mpu f a (ObjectProperty.homMk g' : unitQ ⟶ N) oneU)).symm
  have e1 : (descF f a).map (ObjectProperty.homMk g : unitQ ⟶ N) =
      (descF f a).map (ObjectProperty.homMk g' : unitQ ⟶ N) :=
    (cancel_mono ε.hom).1 (GaloisDescentData.Hom.ext key)
  have e2 := (homEquiv f a unitQ N).injective e1
  have e3 : g = g' := congrArg (fun φ : unitQ ⟶ N => φ.hom) e2
  rw [e3]

/-- **Every invariant section is in the image of `Ψ`.** -/
theorem Ψ_surjective (t : Γ(E.module, ⊤))
    (ht : ∀ σ : G, Scheme.Modules.Hom.app (E.φ σ).hom ⊤ t = mpu (twist G f a σ) E.module t) :
    ∃ s, Ψ f a N E ε s = t := by
  obtain ⟨h, hh0⟩ := (eval_pullUnit_bijective f E.module).2 t
  have hh : Scheme.Modules.Hom.app h ⊤ (mpu f (unitQ (Y := Y)).obj oneU) = t := hh0
  let H : (descF f a).obj unitQ ⟶ E :=
    ⟨h, fun σ => by
      apply (eval_pullUnit_bijective f ((Scheme.Modules.pullback (twist G f a σ)).obj E.module)).1
      change Scheme.Modules.Hom.app ((Scheme.Modules.pullback (twist G f a σ)).map h) ⊤
          (Scheme.Modules.Hom.app (((descF f a).obj unitQ).φ σ).hom ⊤
            (mpu f (SheafOfModules.unit Y.ringCatSheaf) oneU)) =
        Scheme.Modules.Hom.app (E.φ σ).hom ⊤
          (Scheme.Modules.Hom.app h ⊤ (mpu f (SheafOfModules.unit Y.ringCatSheaf) oneU))
      rw [canonical_φ_mpu f a unitQ σ oneU]
      erw [pullback_map_mpu]
      exact (congrArg (mpu (twist G f a σ) E.module) hh).trans
        ((ht σ).symm.trans (congrArg (Scheme.Modules.Hom.app (E.φ σ).hom ⊤) hh.symm))⟩
  let g := (homEquiv f a unitQ N).symm (H ≫ ε.inv)
  refine ⟨Scheme.Modules.Hom.app g.hom ⊤ oneU, ?_⟩
  have hg : (descF f a).map g = H ≫ ε.inv := (homEquiv f a unitQ N).apply_symm_apply _
  have e1 := descF_map_mpu f a g oneU
  refine (congrArg (Scheme.Modules.Hom.app ε.hom.hom ⊤) e1.symm).trans ?_
  rw [hg]
  change Scheme.Modules.Hom.app (H.hom ≫ ε.inv.hom ≫ ε.hom.hom) ⊤ _ = t
  rw [← GaloisDescentData.comp_hom, ε.inv_hom_id, GaloisDescentData.id_hom, Category.comp_id]
  exact hh

end RamanujanWeil.B6

