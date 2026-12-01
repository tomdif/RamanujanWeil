import RamanujanWeil.Arith.C15Pull
import RamanujanWeil.Arith.C9Compare
import RamanujanWeil.Arith.C7EndP
import RamanujanWeil.Arith.C5Scale

/-!
# C16 — a second datum on `L ⊠ L'` is a character twist

`exists_char_family`: a cocycle family `φ'` on an invertible datum `D` is `c · D.φ` for a character
`c : G →* kˣ`. `charOf`: the character of `Tor` with `charOf c (xOf g) = (c g)⁻¹`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Descent MonoidalCategory

universe v u

noncomputable section

namespace RamanujanWeil.C9

variable {G : Type v} [Group G] {X Y : Scheme.{u}} (f : X ⟶ Y) (a : Gᵐᵒᵖ →* Aut (Over.mk f))
  (k : Type u) [Field k] (π : X ⟶ Spec (.of k))
  [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop)]

/-- **A cocycle family on an invertible datum is a character multiple.** -/
theorem exists_char_family (D : GaloisDescentData G f a)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 D.module] (hP : 𝟙 D.module ≠ 0)
    (hlin : ∀ σ (c : k) {M N : X.Modules} (g : M ⟶ N),
      letI := modulesLinearOverField k π
      (Scheme.Modules.pullback (GaloisDescentData.twist G f a σ)).map (c • g) =
        c • (Scheme.Modules.pullback (GaloisDescentData.twist G f a σ)).map g)
    (φ' : ∀ σ : G, D.module ≅ (Scheme.Modules.pullback (GaloisDescentData.twist G f a σ)).obj
      D.module)
    (hcoc : ∀ σ τ, φ' (σ * τ) = φ' σ ≪≫
      (Scheme.Modules.pullback (GaloisDescentData.twist G f a σ)).mapIso (φ' τ) ≪≫
        (GaloisDescentData.pullbackMulIso G f a σ τ).app D.module) :
    ∃ c : G →* kˣ, ∀ σ, letI := modulesLinearOverField k π;
      (φ' σ).hom = ((c σ : kˣ) : k) • (D.φ σ).hom := by
  letI := modulesLinearOverField k π
  choose c0 hc0 using fun σ => exists_scalar_ratio f a k π D φ' σ
  have hmul := scalar_ratio_mul f a k π D hP φ' hcoc hlin c0 hc0
  have hne : ∀ σ, c0 σ ≠ 0 := by
    intro σ h0
    apply hP
    have : (φ' σ).hom = 0 := by rw [hc0 σ, h0, zero_smul]
    rw [← (φ' σ).hom_inv_id, this, zero_comp]
  have h1 : c0 1 = 1 := by
    have := hmul 1 1
    rw [mul_one] at this
    exact (mul_eq_left₀ (hne 1)).mp this.symm
  let cU : G →* kˣ :=
    { toFun := fun σ => Units.mk0 (c0 σ) (hne σ)
      map_one' := Units.ext h1
      map_mul' := fun σ τ => Units.ext (hmul σ τ) }
  exact ⟨cU, fun σ => hc0 σ⟩

end RamanujanWeil.C9

/-- Inverse of a unit multiple. -/
theorem inv_smul_unit {C : Type*} [Category C] [Preadditive C] {k : Type*} [Field k] [Linear k C]
    {P Q : C} (u : kˣ) (φ : P ⟶ Q) [IsIso φ] [IsIso ((u : k) • φ)] :
    inv ((u : k) • φ) = ((u⁻¹ : kˣ) : k) • inv φ := by
  apply IsIso.inv_eq_of_hom_inv_id
  rw [Linear.smul_comp, Linear.comp_smul, IsIso.hom_inv_id, smul_smul, Units.mul_inv, one_smul]

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil
  RamanujanWeil.Arith.Deuring.Geom.G6 RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois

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

/-- The character of `Tor` attached to a character `c` of `Γ`: `x ↦ c(x, v x)⁻¹`. -/
def charOf (c : Γ ℓ v n →* (AlgebraicClosure K)ˣ) :
    Tor S.J (ℓ ^ (n + 1)) →+ Additive (AlgebraicClosure K)ˣ where
  toFun x := Additive.ofMul (c ⟨grHom ℓ v n (Multiplicative.ofAdd x), ⟨_, rfl⟩⟩)⁻¹
  map_zero' := by
    have : (⟨grHom ℓ v n (Multiplicative.ofAdd 0), ⟨_, rfl⟩⟩ : Γ ℓ v n) = 1 :=
      Subtype.ext (by simp)
    rw [this, map_one, inv_one, ofMul_one]
  map_add' x y := by
    have : (⟨grHom ℓ v n (Multiplicative.ofAdd (x + y)), ⟨_, rfl⟩⟩ : Γ ℓ v n) =
        ⟨grHom ℓ v n (Multiplicative.ofAdd x), ⟨_, rfl⟩⟩ *
          ⟨grHom ℓ v n (Multiplicative.ofAdd y), ⟨_, rfl⟩⟩ :=
      Subtype.ext (by simp [ofAdd_add])
    rw [this, map_mul, mul_inv, ofMul_mul]

theorem charOf_xOf (c : Γ ℓ v n →* (AlgebraicClosure K)ˣ) (g : Γ ℓ v n) :
    charOf v n c (xOf S S₁ v n g) = Additive.ofMul (c g)⁻¹ := by
  have : (⟨grHom ℓ v n (Multiplicative.ofAdd (xOf S S₁ v n g)), ⟨_, rfl⟩⟩ : Γ ℓ v n) = g :=
    Subtype.ext (grHom_xOf S S₁ v n g)
  change Additive.ofMul (c _)⁻¹ = _
  rw [this]

lemma twistG_prodStr (g : Γ ℓ v n) : twistG S S₁ v n g ≫ prodStr S S₁ = prodStr S S₁ :=
  Over.w (translate g.1).hom

set_option maxHeartbeats 1600000 in
/-- **Every datum on `L ⊠ L'` is that of a character-twisted level.** -/
theorem exists_twistChar_eq (D' : GaloisDescentData (Γ ℓ v n) Q.q.left (action Q))
    (hm : D'.module = externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) :
    ∃ χ : Tor S.J (ℓ ^ (n + 1)) →+ Additive (AlgebraicClosure K)ˣ,
      descDatum v n h h₁ (L.twistChar χ) hN LD LD₁ Q = D' := by
  obtain ⟨M, qc, φ, coc⟩ := D'
  dsimp only at hm
  subst hm
  haveI : SheafOfModules.IsInvertible (S.J ⊗ S₁.J).left.presheaf
      (S.J ⊗ S₁.J).left.ringCatSheaf.2 (descDatum v n h h₁ L hN LD LD₁ Q).module :=
    isInvertible_externalTensorProduct _ _ _ _
      (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ LD.inv)
      (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ LD₁.inv)
  have hP : 𝟙 (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) ≠ 0 :=
    RamanujanWeil.C7.id_ne_zero_of_isInvertible (AlgebraicClosure K) (prodStr S S₁) _
  have hlin : ∀ (g : Γ ℓ v n) (c : AlgebraicClosure K) {M N : (pullback S.J.hom S₁.J.hom).Modules}
      (φ : M ⟶ N),
      letI := modulesLinearOverField (AlgebraicClosure K) (prodStr S S₁)
      (Scheme.Modules.pullback (twistG S S₁ v n g)).map (c • φ) =
        c • (Scheme.Modules.pullback (twistG S S₁ v n g)).map φ := fun g c _ _ φ =>
    RamanujanWeil.B6.pullback_map_smul (AlgebraicClosure K) (twistG S S₁ v n g) (prodStr S S₁)
      (prodStr S S₁) (twistG_prodStr v n g) c φ
  obtain ⟨c, hc⟩ := RamanujanWeil.C9.exists_char_family Q.q.left (action Q) (AlgebraicClosure K)
    (prodStr S S₁) (descDatum v n h h₁ L hN LD LD₁ Q) hP hlin φ coc
  refine ⟨charOf v n c, GaloisDescentData.Obj.ext rfl (heq_of_eq (funext fun g => Iso.ext ?_))⟩
  letI := modulesLinearOverField (AlgebraicClosure K) (prodStr S S₁)
  refine Eq.trans ?_ (hc g).symm
  change inv (prodG v n h h₁ (L.twistChar (charOf v n c)) hN LD LD₁ g) =
    ((c g : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) • inv (prodG v n h h₁ L hN LD LD₁ g)
  have e := prodG_twistChar v n h h₁ hN LD LD₁ L (charOf v n c) g
  rw [charOf_xOf] at e
  simp only [toMul_ofMul] at e
  apply IsIso.inv_eq_of_hom_inv_id
  rw [e, Linear.smul_comp, Linear.comp_smul, IsIso.hom_inv_id, smul_smul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_smul]

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge
