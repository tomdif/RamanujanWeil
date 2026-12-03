import RamanujanWeil.Arith.B6ProdFamily
import RamanujanWeil.Arith.LevelGalois
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.ExternalTensorProductQuasicoherent

/-!
# B6 — the Galois descent datum on `J × J'`

The module `L ⊠ L'` with `φ_γ = (prodG γ)⁻¹` is an object of Stacks' `GaloisDescentData` for the
translation action of `Γ_n` on `J × J' → B_n` (`descDatum`); the cocycle is `prodG_cocycle`.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory WeierstrassCurve WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  Stacks.Zeta RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil
  Stacks.Tag01VSPullbackTensor RamanujanWeil.Arith.Deuring.Geom.G6
  RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois Stacks.Descent

open scoped Classical

attribute [local instance] constModObj

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K] {W₀ W₁ : WeierstrassCurve K} [W₀.IsElliptic]
  [W₁.IsElliptic] {S : Jac.JacSite W₀} {S₁ : Jac.JacSite W₁} {ℓ : ℕ}
  (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S₁.J (ℓ ^ (n + 1))) (n : ℕ)
  (h : DGeomGaps W₀ S ℓ) (h₁ : DGeomGaps W₁ S₁ ℓ)
  (L : CentralExt.GraphLevel ((thetaFamilyOf W₀ S h).H n) ((thetaFamilyOf W₁ S₁ h₁).H n) (v n))
  (hN : 2 ≤ ℓ ^ (n + 1)) (LD : LineWithDivisor S.J.hom (DJ W₀ S (ℓ ^ (n + 1))))
  (LD₁ : LineWithDivisor S₁.J.hom (DJ W₁ S₁ (ℓ ^ (n + 1))))
  [Finite (Γ ℓ v n)] (Q : TranslationQuotient (constJ (Γ ℓ v n)))

lemma isQuasicoherent_LD {W : WeierstrassCurve K} [W.IsElliptic] {T : Jac.JacSite W} {N : ℕ}
    (LD : LineWithDivisor T.J.hom (DJ W T N)) : LD.L.IsQuasicoherent :=
  Stacks.SheafOfModules.isQuasicoherent_of_isInvertible (X := T.J.left.toRingedSpace) LD.L

/-- Iso cocycle from the hom-level cocycle. -/
lemma iso_cocycle_of_hom {C : Type*} [Category C] {X Y Z W : C} (a : Y ⟶ X) [IsIso a]
    (b : Y ≅ Z) (e : Z ≅ W) (c : W ⟶ X) [IsIso c] (h : e.inv ≫ b.inv ≫ a = c) :
    (asIso c).symm = (asIso a).symm ≪≫ b ≪≫ e := by
  apply Iso.ext
  apply (Iso.inv_eq_inv _ _).mp
  simp [← h]

lemma inv_comp_of_eq' {C : Type*} [Category C] {Y Z W : C} (ei : W ⟶ Y) (eh : Y ⟶ W)
    (hie : ei ≫ eh = 𝟙 W) (P : Y ⟶ Z) (c : W ⟶ Z) (hc : P = eh ≫ c) : ei ≫ P = c := by
  rw [hc, ← Category.assoc, hie, Category.id_comp]

lemma inv_comp_of_eq {C : Type*} [Category C] {X Y Z W : C} (e₁ : Y ≅ W) (P : Y ⟶ Z) (c : W ⟶ Z)
    (hc : P = e₁.hom ≫ c) : e₁.inv ≫ P = c := by
  rw [hc, Iso.inv_hom_id_assoc]

lemma twistG_mul (g d : Γ ℓ v n) :
    twistG S S₁ v n g ≫ twistG S S₁ v n d = twistG S S₁ v n (g * d) := by
  rw [← Over.comp_left, ← G6.translate_mul_hom]
  rfl

set_option maxHeartbeats 1000000 in
/-- **The descent cocycle**, in the `twistG` spelling. -/
theorem descCocycle (g d : Γ ℓ v n) :
    (asIso (prodG v n h h₁ L hN LD LD₁ (g * d))).symm =
      (asIso (prodG v n h h₁ L hN LD LD₁ g)).symm ≪≫
        (Scheme.Modules.pullback (twistG S S₁ v n g)).mapIso (asIso (prodG v n h h₁ L hN LD LD₁ d)).symm ≪≫
        (Scheme.Modules.pullbackComp (twistG S S₁ v n g) (twistG S S₁ v n d) ≪≫
          Scheme.Modules.pullbackCongr (twistG_mul v n g d)).app (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) := by
  refine iso_cocycle_of_hom (prodG v n h h₁ L hN LD LD₁ g)
    ((Scheme.Modules.pullback (twistG S S₁ v n g)).mapIso (asIso (prodG v n h h₁ L hN LD LD₁ d)).symm)
    ((Scheme.Modules.pullbackComp (twistG S S₁ v n g) (twistG S S₁ v n d) ≪≫
      Scheme.Modules.pullbackCongr (twistG_mul v n g d)).app (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L)) (prodG v n h h₁ L hN LD LD₁ (g * d)) ?_
  simp only [Iso.app_inv, Iso.trans_inv, NatTrans.comp_app, Category.assoc, Functor.mapIso_inv,
    Iso.symm_inv, asIso_hom]
  exact inv_comp_of_eq' _ _ (Iso.inv_hom_id_app _ _) _ _
    (prodG_cocycle v n h h₁ L hN LD LD₁ g d (twistG_mul v n g d))

set_option maxHeartbeats 1000000 in
/-- **The Galois descent datum `(L ⊠ L', (prodG γ)⁻¹)`.** -/
def descDatum : GaloisDescentData (Γ ℓ v n) Q.q.left (action Q) where
  module := (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L)
  isQuasicoherent := by
    haveI := isQuasicoherent_LD LD
    haveI := isQuasicoherent_LD LD₁
    exact isQuasicoherent_externalTensorProduct _ _ _ _
  φ g := (asIso (prodG v n h h₁ L hN LD LD₁ g)).symm
  cocycle g d := descCocycle v n h h₁ L hN LD LD₁ g d

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

