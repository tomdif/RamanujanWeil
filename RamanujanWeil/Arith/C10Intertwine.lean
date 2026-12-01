import RamanujanWeil.Arith.C10Comm
import RamanujanWeil.Arith.C10ProdComm
import RamanujanWeil.Arith.C1LevelMap
import RamanujanWeil.Arith.B6ProdFamily
import RamanujanWeil.Arith.C5Scale

/-!
# C10 — translation by `(y, 0)` intertwines the descent data of `L` and of `L.conj σ(y)`
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil Stacks.Zeta Stacks.AlgebraicGeometry.ReflexiveModules

open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K] {W₀ W₁ : WeierstrassCurve K} [W₀.IsElliptic]
  [W₁.IsElliptic] {S : Jac.JacSite W₀} {S₁ : Jac.JacSite W₁} {ℓ : ℕ}
  (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S₁.J (ℓ ^ (n + 1))) (n : ℕ)

/-- Translation by `(y, y')` on `J × J'`. -/
abbrev transPair (y : Tor S.J (ℓ ^ (n + 1))) (y' : Tor S₁.J (ℓ ^ (n + 1))) :
    pullback S.J.hom S₁.J.hom ⟶ pullback S.J.hom S₁.J.hom :=
  (G6.translate (lift (pt y) (pt y'))).hom.left

lemma transPair_fst (y : Tor S.J (ℓ ^ (n + 1))) (y' : Tor S₁.J (ℓ ^ (n + 1))) :
    transPair n y y' ≫ pullback.fst S.J.hom S₁.J.hom =
      pullback.fst S.J.hom S₁.J.hom ≫ famτ W₀ S y :=
  G6.translate_lift_fst _ _

lemma transPair_snd (y : Tor S.J (ℓ ^ (n + 1))) (y' : Tor S₁.J (ℓ ^ (n + 1))) :
    transPair n y y' ≫ pullback.snd S.J.hom S₁.J.hom =
      pullback.snd S.J.hom S₁.J.hom ≫ famτ W₁ S₁ y' :=
  G6.translate_lift_snd _ _

lemma translate_comm_left {A : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj A]
    [IsCommMonObj A] (a b : 𝟙_ (Over (Spec (.of (AlgebraicClosure K)))) ⟶ A) :
    (G6.translate a).hom.left ≫ (G6.translate b).hom.left =
      (G6.translate b).hom.left ≫ (G6.translate a).hom.left := by
  rw [← Over.comp_left, ← Over.comp_left, ← G6.translate_mul_hom, ← G6.translate_mul_hom,
    mul_comm]

variable (h : DGeomGaps W₀ S ℓ) (h₁ : DGeomGaps W₁ S₁ ℓ)
  (L : CentralExt.GraphLevel ((thetaFamilyOf W₀ S h).H n) ((thetaFamilyOf W₁ S₁ h₁).H n) (v n))
  (hN : 2 ≤ ℓ ^ (n + 1)) (LD : LineWithDivisor S.J.hom (DJ W₀ S (ℓ ^ (n + 1))))
  (LD₁ : LineWithDivisor S₁.J.hom (DJ W₁ S₁ (ℓ ^ (n + 1))))

/-- The translation factor map `Θ_y : t_{(y,0)}^*(L ⊠ L') ⟶ L ⊠ L'`. -/
def Θy (y : Tor S.J (ℓ ^ (n + 1))) :
    (Scheme.Modules.pullback (transPair n y 0)).obj
        (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) ⟶
      externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L :=
  prodHom S.J.hom S₁.J.hom LD.L LD₁.L (transPair n y 0) (famτ W₀ S y) (famτ W₁ S₁ (0 : Tor S₁.J (ℓ ^ (n + 1))))
    (transPair_fst n y 0) (transPair_snd n y 0) (famψ W₀ S h n L.σ L.hσ h.aj hN LD y)
    (famψ W₁ S₁ h₁ n (σ₁ v n h h₁ L) (hσ₁ v n h h₁ L) h₁.aj hN LD₁ 0)

lemma σ₁_zero_central (z : (thetaFamilyOf W₁ S₁ h₁).G n) :
    σ₁ v n h h₁ L 0 * z = z * σ₁ v n h h₁ L 0 := by
  have hp : ((thetaFamilyOf W₁ S₁ h₁).H n).p (σ₁ v n h h₁ L 0) = 1 :=
    (hσ₁ v n h h₁ L 0).trans ofAdd_zero
  obtain ⟨a, ha⟩ := (((thetaFamilyOf W₁ S₁ h₁).H n).exact _).1 hp
  rw [← ha]
  exact ((thetaFamilyOf W₁ S₁ h₁).H n).central a z

lemma conj_amb (y x : Tor S.J (ℓ ^ (n + 1))) :
    famθ W₀ S h n L.σ y * famθ W₀ S h n L.σ x =
      famθ W₀ S h n (L.conj (L.σ y)).σ x * famθ W₀ S h n L.σ y :=
  congrArg Subtype.val (show L.σ y * L.σ x = (L.σ y * L.σ x * (L.σ y)⁻¹) * L.σ y by group)

lemma famτ_comm₀ {N : ℕ} (a b : Tor S.J N) :
    famτ W₀ S a ≫ famτ W₀ S b = famτ W₀ S b ≫ famτ W₀ S a := translate_comm_left _ _

lemma famτ_comm₁ {N : ℕ} (a b : Tor S₁.J N) :
    famτ W₁ S₁ a ≫ famτ W₁ S₁ b = famτ W₁ S₁ b ≫ famτ W₁ S₁ a := translate_comm_left _ _

lemma transPair_twistG_comm [Finite (Γ ℓ v n)] (y : Tor S.J (ℓ ^ (n + 1))) (g : Γ ℓ v n) :
    transPair n y (0 : Tor S₁.J (ℓ ^ (n + 1))) ≫ twistG S S₁ v n g = twistG S S₁ v n g ≫ transPair n y (0 : Tor S₁.J (ℓ ^ (n + 1))) :=
  translate_comm_left _ _

set_option maxHeartbeats 1600000 in
/-- **Translation intertwines the descent maps of `L` and of `L.conj σ(y)`**
(product-map form). -/
theorem prodHom_intertwine [Finite (Γ ℓ v n)] (y : Tor S.J (ℓ ^ (n + 1))) (g : Γ ℓ v n) :
    (Scheme.Modules.pullbackComp (transPair n y (0 : Tor S₁.J (ℓ ^ (n + 1)))) (twistG S S₁ v n g)).inv.app (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) ≫
        (Scheme.Modules.pullback (transPair n y (0 : Tor S₁.J (ℓ ^ (n + 1))))).map (prodHom S.J.hom S₁.J.hom LD.L LD₁.L (twistG S S₁ v n g) (famτ W₀ S (xOf S S₁ v n g)) (famτ W₁ S₁ (v n (xOf S S₁ v n g))) (twistG_fst S S₁ v n g) (twistG_snd S S₁ v n g) (famψ W₀ S h n L.σ L.hσ h.aj hN LD (xOf S S₁ v n g)) (famψ W₁ S₁ h₁ n (σ₁ v n h h₁ L) (hσ₁ v n h h₁ L) h₁.aj hN LD₁ (v n (xOf S S₁ v n g)))) ≫
        prodHom S.J.hom S₁.J.hom LD.L LD₁.L (transPair n y (0 : Tor S₁.J (ℓ ^ (n + 1)))) (famτ W₀ S y) (famτ W₁ S₁ (0 : Tor S₁.J (ℓ ^ (n + 1)))) (transPair_fst n y (0 : Tor S₁.J (ℓ ^ (n + 1)))) (transPair_snd n y (0 : Tor S₁.J (ℓ ^ (n + 1)))) (famψ W₀ S h n L.σ L.hσ h.aj hN LD y) (famψ W₁ S₁ h₁ n (σ₁ v n h h₁ L) (hσ₁ v n h h₁ L) h₁.aj hN LD₁ (0 : Tor S₁.J (ℓ ^ (n + 1)))) =
      (Scheme.Modules.pullbackCongr (transPair_twistG_comm v n y g)).hom.app _ ≫
        (Scheme.Modules.pullbackComp (twistG S S₁ v n g) (transPair n y (0 : Tor S₁.J (ℓ ^ (n + 1))))).inv.app (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) ≫
        (Scheme.Modules.pullback (twistG S S₁ v n g)).map (prodHom S.J.hom S₁.J.hom LD.L LD₁.L (transPair n y (0 : Tor S₁.J (ℓ ^ (n + 1)))) (famτ W₀ S y) (famτ W₁ S₁ (0 : Tor S₁.J (ℓ ^ (n + 1)))) (transPair_fst n y (0 : Tor S₁.J (ℓ ^ (n + 1)))) (transPair_snd n y (0 : Tor S₁.J (ℓ ^ (n + 1)))) (famψ W₀ S h n L.σ L.hσ h.aj hN LD y) (famψ W₁ S₁ h₁ n (σ₁ v n h h₁ L) (hσ₁ v n h h₁ L) h₁.aj hN LD₁ (0 : Tor S₁.J (ℓ ^ (n + 1))))) ≫
        prodHom S.J.hom S₁.J.hom LD.L LD₁.L (twistG S S₁ v n g) (famτ W₀ S (xOf S S₁ v n g)) (famτ W₁ S₁ (v n (xOf S S₁ v n g))) (twistG_fst S S₁ v n g) (twistG_snd S S₁ v n g) (famψ W₀ S h n (L.conj (L.σ y)).σ (L.conj (L.σ y)).hσ h.aj hN LD (xOf S S₁ v n g)) (famψ W₁ S₁ h₁ n (σ₁ v n h h₁ L) (hσ₁ v n h h₁ L) h₁.aj hN LD₁ (v n (xOf S S₁ v n g))) :=
  prodHom_comm S.J.hom S₁.J.hom LD.L LD₁.L _ _ _ _ _ _ _ _
    (transPair_twistG_comm v n y g) (famτ_comm₀ y (xOf S S₁ v n g)) (famτ_comm₁ (0 : Tor S₁.J (ℓ ^ (n + 1))) (v n (xOf S S₁ v n g))) _ _ _ _ _ _ _ _
    (fam_comm W₀ S h n h.aj hN LD L.σ (L.conj (L.σ y)).σ L.hσ (L.conj (L.σ y)).hσ y
      (xOf S S₁ v n g) (conj_amb v n h h₁ L y (xOf S S₁ v n g)) (famτ_comm₀ y (xOf S S₁ v n g)))
    (fam_comm W₁ S₁ h₁ n h₁.aj hN LD₁ (σ₁ v n h h₁ L) (σ₁ v n h h₁ L) (hσ₁ v n h h₁ L)
      (hσ₁ v n h h₁ L) (0 : Tor S₁.J (ℓ ^ (n + 1))) (v n (xOf S S₁ v n g))
      (congrArg Subtype.val (σ₁_zero_central v n h h₁ L _)) (famτ_comm₁ _ _))

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge


