import RamanujanWeil.Arith.B7S1c
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceGeneratingSections

/-!
# B7 — `Ψ` is `k`-linear

Pulling back a section is semilinear along `f^♯`, `ε` is `𝒪`-linear, and `f^♯` respects the base
scalars when `f` lies over `Spec k`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace RamanujanWeil.B6

open Stacks.Descent Stacks.Descent.GaloisDescentData RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections

/-- Pulling back a global section is semilinear along `f^♯`. -/
theorem mpu_smul {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) (r : Γ(Y, ⊤)) (s : Γ(M, ⊤)) :
    mpu f M (r • s) = f.appTop r • mpu f M s :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op ⊤) |>.hom.map_smul r s

theorem mpu_add {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) (s s' : Γ(M, ⊤)) :
    mpu f M (s + s') = mpu f M s + mpu f M s' :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op ⊤) |>.hom.map_add s s'

/-- A module morphism is linear over global functions on global sections. -/
theorem hom_app_smul {X : Scheme.{u}} {M M' : X.Modules} (φ : M ⟶ M') (r : Γ(X, ⊤))
    (s : Γ(M, ⊤)) :
    Scheme.Modules.Hom.app φ ⊤ (r • s) = r • Scheme.Modules.Hom.app φ ⊤ s :=
  (φ.val.app (op ⊤)).hom.map_smul r s

/-- Base scalars are preserved by `f^♯` for `f` over `Spec k`. -/
theorem appTop_baseRingHom (k : Type u) [Field k] {X Y : Scheme.{u}} (f : X ⟶ Y)
    (πX : X ⟶ Spec (.of k)) (πY : Y ⟶ Spec (.of k)) (hπ : f ≫ πY = πX) (c : k) :
    letI : X.Over (Spec (.of k)) := ⟨πX⟩
    letI : Y.Over (Spec (.of k)) := ⟨πY⟩
    f.appTop (baseRingHom k Y c) = baseRingHom k X c := by
  letI : X.Over (Spec (.of k)) := ⟨πX⟩
  letI : Y.Over (Spec (.of k)) := ⟨πY⟩
  change f.appTop (((Scheme.ΓSpecIso (.of k)).inv ≫ πY.appTop).hom c) =
    ((Scheme.ΓSpecIso (.of k)).inv ≫ πX.appTop).hom c
  rw [← hπ, Scheme.Hom.comp_appTop]
  rfl

variable {G : Type v} [Group G] [Finite G] {X Y : Scheme.{u}} (f : X ⟶ Y)
  [IsFinite f] [Etale f] [Surjective f] (a : Gᵐᵒᵖ →* Aut (Over.mk f))
  [IsIso (galoisCoverComparison f a)]
  (N : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory)
  (E : GaloisDescentData G f a) (ε : (descF f a).obj N ≅ E)

/-- **`Ψ` as a `k`-linear map.** -/
noncomputable def ΨL (k : Type u) [Field k] (πX : X ⟶ Spec (.of k)) (πY : Y ⟶ Spec (.of k))
    (hπ : f ≫ πY = πX) :
    letI : X.Over (Spec (.of k)) := ⟨πX⟩
    letI : Y.Over (Spec (.of k)) := ⟨πY⟩
    letI := globalSectionsModule k Y N.obj
    letI := globalSectionsModule k X E.module
    Γ(N.obj, ⊤) →ₗ[k] Γ(E.module, ⊤) :=
  letI : X.Over (Spec (.of k)) := ⟨πX⟩
  letI : Y.Over (Spec (.of k)) := ⟨πY⟩
  letI := globalSectionsModule k Y N.obj
  letI := globalSectionsModule k X E.module
  { toFun := Ψ f a N E ε
    map_add' := fun s s' =>
      (congrArg (Scheme.Modules.Hom.app ε.hom.hom ⊤) (mpu_add f N.obj s s')).trans
        ((ε.hom.hom.val.app (op ⊤)).hom.map_add _ _)
    map_smul' := fun c s => by
      have h1 := mpu_smul f N.obj (baseRingHom k Y c) s
      have h2 := hom_app_smul ε.hom.hom (f.appTop (baseRingHom k Y c)) (mpu f N.obj s)
      have h3 := appTop_baseRingHom k f πX πY hπ c
      exact (congrArg (Scheme.Modules.Hom.app ε.hom.hom ⊤) h1).trans (h2.trans (by rw [h3]; rfl)) }

end RamanujanWeil.B6

