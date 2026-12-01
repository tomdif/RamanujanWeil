import RamanujanWeil.Arith.B6Family
import RamanujanWeil.Arith.B6Iso
import RamanujanWeil.Arith.B6Twist
import RamanujanWeil.Arith.DeuringG7LevelDescent

/-!
# B6 — the product family on `J × J'` and its exact cocycle

For a level structure `L = (σ, σ', c)` over `graph(v_n)` and `g = (x, v x) ∈ Γ_n`, the product
descent map `prodG g : t_g^* (L ⊠ L') ⟶ L ⊠ L'` is `prodHom` of the curve factor maps of
`σ x` and `σ' x`. The curve defects `c` and `−c` cancel, so the cocycle is exact
(`prodG_cocycle`).
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory WeierstrassCurve WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  Stacks.Zeta Stacks.AlgebraicGeometry.ReflexiveModules RamanujanWeil.Arith.Deuring.Geom.G7
  RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil Stacks.Tag01VSPullbackTensor

open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K] {W₀ W₁ : WeierstrassCurve K} [W₀.IsElliptic]
  [W₁.IsElliptic] (S : Jac.JacSite W₀) (S₁ : Jac.JacSite W₁) {ℓ : ℕ}
  (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S₁.J (ℓ ^ (n + 1))) (n : ℕ)

/-! ### Points of `Γ_n` -/

lemma grHom_injective : Function.Injective (grHom ℓ v n) := by
  intro x y hxy
  have h := congrArg (· ≫ fst S.J S₁.J) hxy
  simp only [grHom, MonoidHom.coe_mk, OneHom.coe_mk, lift_fst] at h
  apply Multiplicative.toAdd.injective
  exact Subtype.ext (Additive.toMul.injective h)

/-- The torsion point `x` with `g = (x, v x)`. -/
def xOf (g : Γ ℓ v n) : Tor S.J (ℓ ^ (n + 1)) := Multiplicative.toAdd g.2.choose

lemma grHom_xOf (g : Γ ℓ v n) : grHom ℓ v n (Multiplicative.ofAdd (xOf S S₁ v n g)) = g.1 :=
  g.2.choose_spec

lemma xOf_spec (g : Γ ℓ v n) :
    lift (pt (xOf S S₁ v n g)) (pt (v n (xOf S S₁ v n g))) = g.1 :=
  grHom_xOf S S₁ v n g

lemma xOf_mul (g d : Γ ℓ v n) : xOf S S₁ v n (g * d) = xOf S S₁ v n g + xOf S S₁ v n d := by
  apply Multiplicative.ofAdd.injective
  apply grHom_injective S S₁ v n
  rw [grHom_xOf, ofAdd_add, map_mul, grHom_xOf, grHom_xOf]
  rfl

/-- The twist by `g` on `J ×_k J'`. -/
abbrev twistG (g : Γ ℓ v n) : pullback S.J.hom S₁.J.hom ⟶ pullback S.J.hom S₁.J.hom :=
  (G6.translate g.1).hom.left

lemma twistG_fst (g : Γ ℓ v n) :
    twistG S S₁ v n g ≫ pullback.fst S.J.hom S₁.J.hom =
      pullback.fst S.J.hom S₁.J.hom ≫ famτ W₀ S (xOf S S₁ v n g) := by
  unfold twistG
  rw [← xOf_spec S S₁ v n g]
  exact G6.translate_lift_fst _ _

lemma twistG_snd (g : Γ ℓ v n) :
    twistG S S₁ v n g ≫ pullback.snd S.J.hom S₁.J.hom =
      pullback.snd S.J.hom S₁.J.hom ≫ famτ W₁ S₁ (v n (xOf S S₁ v n g)) := by
  unfold twistG
  rw [← xOf_spec S S₁ v n g]
  exact G6.translate_lift_snd _ _

/-! ### The second curve's family, indexed by points of `J'` -/

variable {S S₁} (h : DGeomGaps W₀ S ℓ) (h₁ : DGeomGaps W₁ S₁ ℓ)
  (L : CentralExt.GraphLevel ((thetaFamilyOf W₀ S h).H n) ((thetaFamilyOf W₁ S₁ h₁).H n) (v n))

/-- `σ'` re-indexed by points of `J'`. -/
abbrev σ₁ (y : Tor S₁.J (ℓ ^ (n + 1))) : (thetaFamilyOf W₁ S₁ h₁).G n := L.σ' ((v n).symm y)

lemma hσ₁ (y : Tor S₁.J (ℓ ^ (n + 1))) :
    ((thetaFamilyOf W₁ S₁ h₁).H n).p (σ₁ v n h h₁ L y) = Multiplicative.ofAdd y := by
  rw [L.hσ', AddEquiv.apply_symm_apply]

/-- The defect of `σ'`, re-indexed. -/
abbrev c₁ (y y' : Tor S₁.J (ℓ ^ (n + 1))) : Additive (AlgebraicClosure K)ˣ :=
  -(L.c ((v n).symm y) ((v n).symm y'))

lemma hc₁ (y y' : Tor S₁.J (ℓ ^ (n + 1))) :
    σ₁ v n h h₁ L y * σ₁ v n h h₁ L y' =
      σ₁ v n h h₁ L (y + y') *
        ((thetaFamilyOf W₁ S₁ h₁).H n).ι (Multiplicative.ofAdd (c₁ v n h h₁ L y y')) := by
  rw [L.hc', ← map_add]

/-! ### The product family -/

variable (hN : 2 ≤ ℓ ^ (n + 1)) (LD : LineWithDivisor S.J.hom (DJ W₀ S (ℓ ^ (n + 1))))
  (LD₁ : LineWithDivisor S₁.J.hom (DJ W₁ S₁ (ℓ ^ (n + 1))))

/-- **The product descent map of `g`.** -/
def prodG (g : Γ ℓ v n) :
    (Scheme.Modules.pullback (twistG S S₁ v n g)).obj
        (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) ⟶
      externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L :=
  prodHom S.J.hom S₁.J.hom LD.L LD₁.L (twistG S S₁ v n g) (famτ W₀ S (xOf S S₁ v n g))
    (famτ W₁ S₁ (v n (xOf S S₁ v n g))) (twistG_fst S S₁ v n g)
    (twistG_snd S S₁ v n g)
    (famψ W₀ S h n L.σ L.hσ h.aj hN LD (xOf S S₁ v n g))
    (famψ W₁ S₁ h₁ n (σ₁ v n h h₁ L) (hσ₁ v n h h₁ L) h₁.aj hN LD₁
      (v n (xOf S S₁ v n g)))

instance (g : Γ ℓ v n) : IsIso (prodG v n h h₁ L hN LD LD₁ g) := by
  unfold prodG
  infer_instance

set_option maxHeartbeats 800000 in
/-- **The exact product cocycle.** -/
theorem prodG_cocycle (g d : Γ ℓ v n)
    (hm : twistG S S₁ v n g ≫ twistG S S₁ v n d = twistG S S₁ v n (g * d)) :
    (Scheme.Modules.pullbackComp (twistG S S₁ v n g) (twistG S S₁ v n d)).inv.app
        (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) ≫
        (Scheme.Modules.pullback (twistG S S₁ v n g)).map (prodG v n h h₁ L hN LD LD₁ d) ≫
        prodG v n h h₁ L hN LD LD₁ g =
      (Scheme.Modules.pullbackCongr hm).hom.app _ ≫ prodG v n h h₁ L hN LD LD₁ (g * d) := by
  have hx := xOf_mul S S₁ v n g d
  have ha : famτ W₀ S (xOf S S₁ v n g) ≫ famτ W₀ S (xOf S S₁ v n d) =
      famτ W₀ S (xOf S S₁ v n (g * d)) := by rw [famτ_add, hx]
  have hb : famτ W₁ S₁ (v n (xOf S S₁ v n g)) ≫ famτ W₁ S₁ (v n (xOf S S₁ v n d)) =
      famτ W₁ S₁ (v n (xOf S S₁ v n (g * d))) := by rw [famτ_add, hx, map_add]
  have h0 := fam_cocycle W₀ S h n L.σ L.hσ h.aj hN LD L.c L.hc (xOf S S₁ v n g)
    (xOf S S₁ v n d) (xOf S S₁ v n (g * d)) hx.symm ha
  have h1 := fam_cocycle W₁ S₁ h₁ n (σ₁ v n h h₁ L) (hσ₁ v n h h₁ L) h₁.aj hN LD₁
    (c₁ v n h h₁ L) (hc₁ v n h h₁ L) (v n (xOf S S₁ v n g)) (v n (xOf S S₁ v n d))
    (v n (xOf S S₁ v n (g * d))) (by rw [hx, map_add]) hb
  simp only [c₁, AddEquiv.symm_apply_apply, toMul_neg] at h1
  exact prodHom_cocycle S.J.hom S₁.J.hom (AlgebraicClosure K) S.J.hom S₁.J.hom
    (pullback.fst S.J.hom S₁.J.hom ≫ S.J.hom) rfl pullback.condition.symm hm ha hb
    _ _ _ _ _ _ _ _ _ _ _ _ (Additive.toMul (L.c (xOf S S₁ v n g) (xOf S S₁ v n d))) h0 h1

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

