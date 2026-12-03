import RamanujanWeil.Arith.B7K4
import RamanujanWeil.Arith.B6Obj
import RamanujanWeil.Arith.KunnethSections

/-!
# B7 — the descent action is the level representation

`Φ : Γ(J × J', L ⊠ L') ≃ₗ L(N·O) ⊗ L(N·O)'` (Künneth + coordinates) intertwines `T_γ` with
`levelRep (x)`, `x = xOf γ` (`Φ_Tγ`).
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory WeierstrassCurve WeierstrassCurve.Affine Opposite TensorProduct
open scoped CategoryTheory.MonObj

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  Stacks.Zeta RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil
  Stacks.Tag01VSPullbackTensor Stacks.SheafOfModules.TensorStalkRingedSpace
  RamanujanWeil.Arith.KunnethSections Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections
  RamanujanWeil.Arith.Deuring.Geom.G7.LevelDescent

open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K]

/-- The `k̄`-structure on `J`. -/
abbrev jOver {W : WeierstrassCurve K} [W.IsElliptic] (T : Jac.JacSite W) :
    T.J.left.Over (Spec (.of (AlgebraicClosure K))) := ⟨T.J.hom⟩

/-- Coordinates in the `globalSectionsModule` vocabulary. -/
def coordG {W : WeierstrassCurve K} [W.IsElliptic] (T : Jac.JacSite W) {N : ℕ} (hN : 1 ≤ N)
    (LD : LineWithDivisor T.J.hom (DJ W T N)) :
    letI := jOver T
    letI := globalSectionsModule (AlgebraicClosure K) T.J.left LD.L
    Γ(LD.L, ⊤) ≃ₗ[AlgebraicClosure K] DGeom.rrSpace (Wbar W) N :=
  coordRR W T hN LD

variable {W₀ W₁ : WeierstrassCurve K} [W₀.IsElliptic]
  [W₁.IsElliptic] {S : Jac.JacSite W₀} {S₁ : Jac.JacSite W₁} {ℓ : ℕ}
  (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S₁.J (ℓ ^ (n + 1))) (n : ℕ)
  (h : DGeomGaps W₀ S ℓ) (h₁ : DGeomGaps W₁ S₁ ℓ)
  (L : CentralExt.GraphLevel ((thetaFamilyOf W₀ S h).H n) ((thetaFamilyOf W₁ S₁ h₁).H n) (v n))
  (hN : 2 ≤ ℓ ^ (n + 1)) (LD : LineWithDivisor S.J.hom (DJ W₀ S (ℓ ^ (n + 1))))
  (LD₁ : LineWithDivisor S₁.J.hom (DJ W₁ S₁ (ℓ ^ (n + 1))))

/-- The `k̄`-structure on `J × J'` through the first projection. -/
abbrev prodOver : (pullback S.J.hom S₁.J.hom).Over (Spec (.of (AlgebraicClosure K))) :=
  ⟨pullback.fst S.J.hom S₁.J.hom ≫ S.J.hom⟩

/-- **Künneth + coordinates**: `Γ(J × J', L ⊠ L') ≃ₗ L(N·O) ⊗ L(N·O)'`. -/
def Φsec :
    letI := prodOver (S := S) (S₁ := S₁)
    letI := globalSectionsModule (AlgebraicClosure K) _
      (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L)
    Γ(externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L, ⊤) ≃ₗ[AlgebraicClosure K]
      (DGeom.rrSpace (Wbar W₀) (ℓ ^ (n + 1)) ⊗[AlgebraicClosure K]
        DGeom.rrSpace (Wbar W₁) (ℓ ^ (n + 1))) :=
  letI := jOver S
  letI := jOver S₁
  letI := globalSectionsModule (AlgebraicClosure K) S.J.left LD.L
  letI := globalSectionsModule (AlgebraicClosure K) S₁.J.left LD₁.L
  haveI := isQuasicoherent_LD LD
  haveI := isQuasicoherent_LD LD₁
  haveI : IsProper (S.J.left ↘ Spec (.of (AlgebraicClosure K))) := (inferInstance : IsProper S.J.hom)
  haveI : IsProper (S₁.J.left ↘ Spec (.of (AlgebraicClosure K))) :=
    (inferInstance : IsProper S₁.J.hom)
  (kunnethSectionsEquivOver (AlgebraicClosure K) LD.L LD₁.L).symm ≪≫ₗ
    TensorProduct.congr (coordG S (by omega) LD) (coordG S₁ (by omega) LD₁)

lemma presheaf_map_top_id {Z : Scheme.{u}} (M : Z.Modules) (h : (⊤ : Z.Opens) ≤ ⊤)
    (x : Γ(M, ⊤)) : M.presheaf.map (homOfLE h).op x = x := by
  rw [show homOfLE h = 𝟙 _ from Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id]
  rfl

include hN in
/-- `Φsec` on a pure Künneth tensor. -/
theorem Φsec_ktensor (a : Γ(LD.L, ⊤)) (b : Γ(LD₁.L, ⊤)) :
    Φsec n hN LD LD₁ (ktensor n LD LD₁ a b) =
      coordRR W₀ S (by omega) LD a ⊗ₜ coordRR W₁ S₁ (by omega) LD₁ b := by
  letI := jOver S
  letI := jOver S₁
  letI := globalSectionsModule (AlgebraicClosure K) S.J.left LD.L
  letI := globalSectionsModule (AlgebraicClosure K) S₁.J.left LD₁.L
  haveI := isQuasicoherent_LD LD
  haveI := isQuasicoherent_LD LD₁
  haveI : IsProper (S.J.left ↘ Spec (.of (AlgebraicClosure K))) := (inferInstance : IsProper S.J.hom)
  haveI : IsProper (S₁.J.left ↘ Spec (.of (AlgebraicClosure K))) :=
    (inferInstance : IsProper S₁.J.hom)
  have hk : kunnethSectionsEquivOver (AlgebraicClosure K) LD.L LD₁.L (a ⊗ₜ b) =
      ktensor n LD LD₁ a b := by
    rw [kunnethSectionsEquivOver_tmul]
    unfold externalTensorSection ktensor
    erw [presheaf_map_top_id, presheaf_map_top_id]
    rfl
  have hs := congrArg (kunnethSectionsEquivOver (AlgebraicClosure K) LD.L LD₁.L).symm hk
  rw [LinearEquiv.symm_apply_apply] at hs
  exact (congrArg (TensorProduct.congr (coordG S (by omega) LD) (coordG S₁ (by omega) LD₁))
    hs.symm).trans rfl

lemma Tγ_add (g : Γ ℓ v n) (s s' : Γ(externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L, ⊤)) :
    Tγ v n h h₁ L hN LD LD₁ g (s + s') =
      Tγ v n h h₁ L hN LD LD₁ g s + Tγ v n h h₁ L hN LD LD₁ g s' := by
  simp only [Tγ, mpu, modulesPullbackUnit, map_add]
  exact (ConcreteCategory.hom (Scheme.Modules.Hom.app (prodG v n h h₁ L hN LD LD₁ g) ⊤)).map_add _ _

lemma Tγ_zero (g : Γ ℓ v n) : Tγ v n h h₁ L hN LD LD₁ g 0 = 0 := by
  simp only [Tγ, mpu, modulesPullbackUnit, map_zero]
  exact (ConcreteCategory.hom (Scheme.Modules.Hom.app (prodG v n h h₁ L hN LD LD₁ g) ⊤)).map_zero

include hN in
lemma Φsec_symm_tmul (a : DGeom.rrSpace (Wbar W₀) (ℓ ^ (n + 1)))
    (b : DGeom.rrSpace (Wbar W₁) (ℓ ^ (n + 1))) :
    (Φsec n hN LD LD₁).symm (a ⊗ₜ b) =
      ktensor n LD LD₁ ((coordRR W₀ S (by omega) LD).symm a)
        ((coordRR W₁ S₁ (by omega) LD₁).symm b) := by
  refine (LinearEquiv.symm_apply_eq _).mpr ?_
  refine Eq.trans ?_ (Φsec_ktensor n hN LD LD₁ _ _).symm
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

set_option maxHeartbeats 1000000 in
/-- **The descent action is the level representation.** -/
theorem Φsec_Tγ (g : Γ ℓ v n) (s : Γ(externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L, ⊤)) :
    Φsec n hN LD LD₁ (Tγ v n h h₁ L hN LD LD₁ g s) =
      thetaLevelRep (isScalarKernel_thetaFamilyOf h n) (isScalarKernel_thetaFamilyOf h₁ n) L
        (Multiplicative.ofAdd (xOf S S₁ v n g)) (Φsec n hN LD LD₁ s) := by
  obtain ⟨w, rfl⟩ : ∃ w, (Φsec n hN LD LD₁).symm w = s :=
    ⟨Φsec n hN LD LD₁ s, LinearEquiv.symm_apply_apply _ _⟩
  rw [LinearEquiv.apply_symm_apply]
  induction w using TensorProduct.induction_on with
  | zero =>
    rw [LinearEquiv.map_zero, Tγ_zero, LinearEquiv.map_zero]
    exact (LinearMap.map_zero _).symm
  | add w w' hw hw' =>
    rw [LinearEquiv.map_add, Tγ_add, LinearEquiv.map_add, hw, hw']
    exact (LinearMap.map_add _ _ _).symm
  | tmul a b =>
    rw [Φsec_symm_tmul]
    refine (congrArg (Φsec n hN LD LD₁) (Tγ_ktensor v n h h₁ L hN LD LD₁ g _ _)).trans ?_
    refine (Φsec_ktensor n hN LD LD₁ _ _).trans ?_
    refine (congrArg₂ (fun p q => p ⊗ₜ[AlgebraicClosure K] q)
      (coordRR_famT W₀ S h n L.σ L.hσ h.aj hN LD _ _)
      (coordRR_famT W₁ S₁ h₁ n (σ₁ v n h h₁ L) (hσ₁ v n h h₁ L) h₁.aj hN LD₁ _ _)).trans ?_
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    change _ = TensorProduct.map _ _ (a ⊗ₜ b)
    rw [TensorProduct.map_tmul]
    simp only [σ₁, AddEquiv.symm_apply_apply]
    rfl

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

