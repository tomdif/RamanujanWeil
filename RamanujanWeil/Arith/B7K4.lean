import RamanujanWeil.Arith.B7Intertwine
import RamanujanWeil.Arith.B7Kunneth
import RamanujanWeil.Arith.B6ProdFamily

/-!
# B7 — the descent action on Künneth tensors

`T_γ s := prodG γ (t_γ^* s)` on `Γ(J × J', L ⊠ L')` sends `pr₁^* a ⊗ pr₂^* b` to
`pr₁^*(T_x a) ⊗ pr₂^*(T'_{v x} b)`, `x = xOf γ` (`Tγ_tensor`).
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory WeierstrassCurve WeierstrassCurve.Affine Opposite
open scoped CategoryTheory.MonObj

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  Stacks.Zeta RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil
  Stacks.Tag01VSPullbackTensor Stacks.SheafOfModules.TensorStalkRingedSpace

open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K] {W₀ W₁ : WeierstrassCurve K} [W₀.IsElliptic]
  [W₁.IsElliptic] {S : Jac.JacSite W₀} {S₁ : Jac.JacSite W₁} {ℓ : ℕ}
  (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S₁.J (ℓ ^ (n + 1))) (n : ℕ)
  (h : DGeomGaps W₀ S ℓ) (h₁ : DGeomGaps W₁ S₁ ℓ)
  (L : CentralExt.GraphLevel ((thetaFamilyOf W₀ S h).H n) ((thetaFamilyOf W₁ S₁ h₁).H n) (v n))
  (hN : 2 ≤ ℓ ^ (n + 1)) (LD : LineWithDivisor S.J.hom (DJ W₀ S (ℓ ^ (n + 1))))
  (LD₁ : LineWithDivisor S₁.J.hom (DJ W₁ S₁ (ℓ ^ (n + 1))))

/-- The pure Künneth tensor `pr₁^* a ⊗ pr₂^* b`. -/
abbrev ktensor (a : Γ(LD.L, ⊤)) (b : Γ(LD₁.L, ⊤)) :
    Γ(externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L, ⊤) :=
  toTensorSheafSection (pullback S.J.hom S₁.J.hom).toRingedSpace _ _ (op ⊤)
    (mpu (pullback.fst S.J.hom S₁.J.hom) LD.L a ⊗ₜ mpu (pullback.snd S.J.hom S₁.J.hom) LD₁.L b)

/-- The descent action on global sections. -/
abbrev Tγ (g : Γ ℓ v n) (s : Γ(externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L, ⊤)) :
    Γ(externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L, ⊤) :=
  Scheme.Modules.Hom.app (prodG v n h h₁ L hN LD LD₁ g) ⊤
    (mpu (twistG S S₁ v n g) (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) s)

/-- **The descent action on a pure Künneth tensor.** -/
theorem Tγ_ktensor (g : Γ ℓ v n) (a : Γ(LD.L, ⊤)) (b : Γ(LD₁.L, ⊤)) :
    Tγ v n h h₁ L hN LD LD₁ g (ktensor n LD LD₁ a b) =
      ktensor n LD LD₁ (famT W₀ S h n L.σ L.hσ h.aj hN LD (xOf S S₁ v n g) a)
        (famT W₁ S₁ h₁ n (σ₁ v n h h₁ L) (hσ₁ v n h h₁ L) h₁.aj hN LD₁
          (v n (xOf S S₁ v n g)) b) :=
  prodHom_mpu S.J.hom S₁.J.hom LD.L LD₁.L _ _ _ _ _ _ _ a b

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

