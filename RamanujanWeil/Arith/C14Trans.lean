import RamanujanWeil.Arith.C13Star
import RamanujanWeil.Arith.C10Intertwine
import RamanujanWeil.Arith.B6Obj

/-!
# C14 — (★) for translation by `(y, 0)`

`descF(t_{q(y,0)}^*N) ≅ descDatum(L.conj σ(y))` whenever `descF N ≅ descDatum L`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

noncomputable section


namespace RamanujanWeil.C11

open RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois Stacks.Descent

/-- (★) with the twist family `t` and the modules `M, M'` given by explicit equal ones. -/
theorem descF_pull_iso_t {G : Type*} [Group G] [Finite G] {X Y : Scheme.{u}} (f : X ⟶ Y)
    (a : Gᵐᵒᵖ →* Aut (Over.mk f)) (τX : X ⟶ X) (τY : Y ⟶ Y) (w : τX ≫ f = f ≫ τY)
    (t : G → (X ⟶ X)) (ht : ∀ σ, GaloisDescentData.twist G f a σ = t σ)
    (hc : ∀ σ, τX ≫ t σ = t σ ≫ τX)
    (N : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory)
    (E E' : GaloisDescentData G f a) (ε : (descF f a).obj N ≅ E)
    (M M' : X.Modules) (hM : E.module = M) (hM' : E'.module = M')
    (Θ : (Scheme.Modules.pullback τX).obj M ≅ M')
    (p : ∀ σ, (Scheme.Modules.pullback (t σ)).obj M ⟶ M)
    (p' : ∀ σ, (Scheme.Modules.pullback (t σ)).obj M' ⟶ M')
    (hp : ∀ σ, HEq (E.φ σ).inv (p σ)) (hp' : ∀ σ, HEq (E'.φ σ).inv (p' σ))
    (hΘ : ∀ σ, (Scheme.Modules.pullbackComp τX (t σ)).inv.app M ≫
        (Scheme.Modules.pullback τX).map (p σ) ≫ Θ.hom =
      (Scheme.Modules.pullbackCongr (hc σ)).hom.app M ≫
        (Scheme.Modules.pullbackComp (t σ) τX).inv.app M ≫
        (Scheme.Modules.pullback (t σ)).map Θ.hom ≫ p' σ) :
    Nonempty ((descF f a).obj ((Stacks.Modules.pullbackQcoh τY).obj N) ≅ E') := by
  subst hM hM'
  obtain rfl : t = fun σ => GaloisDescentData.twist G f a σ := funext fun σ => (ht σ).symm
  refine descF_pull_iso f a τX τY w hc N E E' ε Θ fun σ => ?_
  rw [eq_of_heq (hp σ), eq_of_heq (hp' σ)]
  exact hΘ σ

/-- (★) with all data living on a scheme `X'` equal to `X`. -/
theorem descF_pull_iso_X {G : Type*} [Group G] [Finite G] {X Y : Scheme.{u}} (f : X ⟶ Y)
    (a : Gᵐᵒᵖ →* Aut (Over.mk f)) (X' : Scheme.{u}) (hX : X = X') (τX : X' ⟶ X') (τY : Y ⟶ Y)
    (w : eqToHom hX ≫ τX ≫ eqToHom hX.symm ≫ f = f ≫ τY)
    (t : G → (X' ⟶ X'))
    (ht : ∀ σ, GaloisDescentData.twist G f a σ = eqToHom hX ≫ t σ ≫ eqToHom hX.symm)
    (hc : ∀ σ, τX ≫ t σ = t σ ≫ τX)
    (N : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory)
    (E E' : GaloisDescentData G f a) (ε : (descF f a).obj N ≅ E)
    (M M' : X'.Modules) (hM : HEq E.module M) (hM' : HEq E'.module M')
    (Θ : (Scheme.Modules.pullback τX).obj M ≅ M')
    (p : ∀ σ, (Scheme.Modules.pullback (t σ)).obj M ⟶ M)
    (p' : ∀ σ, (Scheme.Modules.pullback (t σ)).obj M' ⟶ M')
    (hp : ∀ σ, HEq (E.φ σ).inv (p σ)) (hp' : ∀ σ, HEq (E'.φ σ).inv (p' σ))
    (hΘ : ∀ σ, (Scheme.Modules.pullbackComp τX (t σ)).inv.app M ≫
        (Scheme.Modules.pullback τX).map (p σ) ≫ Θ.hom =
      (Scheme.Modules.pullbackCongr (hc σ)).hom.app M ≫
        (Scheme.Modules.pullbackComp (t σ) τX).inv.app M ≫
        (Scheme.Modules.pullback (t σ)).map Θ.hom ≫ p' σ) :
    Nonempty ((descF f a).obj ((Stacks.Modules.pullbackQcoh τY).obj N) ≅ E') := by
  subst hX
  simp only [eqToHom_refl, Category.id_comp] at w ht
  exact descF_pull_iso_t f a τX τY w t ht hc N E E' ε M M' (eq_of_heq hM) (eq_of_heq hM')
    Θ p p' hp hp' hΘ

end RamanujanWeil.C11

namespace RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois

open RamanujanWeil.Arith.Deuring.Geom.G6 Stacks.Descent

attribute [local instance] constModObj

/-- (★) over a generic translation quotient (binder types match `action Q` syntactically). -/
theorem descF_pull_iso_Q {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]
    [IsCommMonObj A] {H : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ A)} [Finite H]
    (Q : TranslationQuotient (constJ H)) (τX : A.left ⟶ A.left) (τY : Q.B.left ⟶ Q.B.left)
    (w : τX ≫ Q.q.left = Q.q.left ≫ τY)
    (t : H → (A.left ⟶ A.left)) (ht : ∀ σ, GaloisDescentData.twist H Q.q.left (action Q) σ = t σ)
    (hc : ∀ σ, τX ≫ t σ = t σ ≫ τX)
    (N : (SheafOfModules.isQuasicoherent Q.B.left.ringCatSheaf).FullSubcategory)
    (E E' : GaloisDescentData H Q.q.left (action Q)) (ε : (descF Q.q.left (action Q)).obj N ≅ E)
    (M M' : A.left.Modules) (hM : E.module = M) (hM' : E'.module = M')
    (Θ : (Scheme.Modules.pullback τX).obj M ≅ M')
    (p : ∀ σ, (Scheme.Modules.pullback (t σ)).obj M ⟶ M)
    (p' : ∀ σ, (Scheme.Modules.pullback (t σ)).obj M' ⟶ M')
    (hp : ∀ σ, HEq (E.φ σ).inv (p σ)) (hp' : ∀ σ, HEq (E'.φ σ).inv (p' σ))
    (hΘ : ∀ σ, (Scheme.Modules.pullbackComp τX (t σ)).inv.app M ≫
        (Scheme.Modules.pullback τX).map (p σ) ≫ Θ.hom =
      (Scheme.Modules.pullbackCongr (hc σ)).hom.app M ≫
        (Scheme.Modules.pullbackComp (t σ) τX).inv.app M ≫
        (Scheme.Modules.pullback (t σ)).map Θ.hom ≫ p' σ) :
    Nonempty ((descF Q.q.left (action Q)).obj ((Stacks.Modules.pullbackQcoh τY).obj N) ≅ E') :=
  RamanujanWeil.C11.descF_pull_iso_t Q.q.left (action Q) τX τY w t ht hc N E E' ε M M' hM hM'
    Θ p p' hp hp' hΘ

/-- `descF_pull_iso_X` over a generic translation quotient. -/
theorem descF_pull_iso_QX {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]
    [IsCommMonObj A] {H : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ A)} [Finite H]
    (Q : TranslationQuotient (constJ H)) (X' : Scheme.{u}) (hX : A.left = X') (τX : X' ⟶ X')
    (τY : Q.B.left ⟶ Q.B.left)
    (w : eqToHom hX ≫ τX ≫ eqToHom hX.symm ≫ Q.q.left = Q.q.left ≫ τY)
    (t : H → (X' ⟶ X'))
    (ht : ∀ σ, GaloisDescentData.twist H Q.q.left (action Q) σ = eqToHom hX ≫ t σ ≫ eqToHom hX.symm)
    (hc : ∀ σ, τX ≫ t σ = t σ ≫ τX)
    (N : (SheafOfModules.isQuasicoherent Q.B.left.ringCatSheaf).FullSubcategory)
    (E E' : GaloisDescentData H Q.q.left (action Q)) (ε : (descF Q.q.left (action Q)).obj N ≅ E)
    (M M' : X'.Modules) (hM : HEq E.module M) (hM' : HEq E'.module M')
    (Θ : (Scheme.Modules.pullback τX).obj M ≅ M')
    (p : ∀ σ, (Scheme.Modules.pullback (t σ)).obj M ⟶ M)
    (p' : ∀ σ, (Scheme.Modules.pullback (t σ)).obj M' ⟶ M')
    (hp : ∀ σ, HEq (E.φ σ).inv (p σ)) (hp' : ∀ σ, HEq (E'.φ σ).inv (p' σ))
    (hΘ : ∀ σ, (Scheme.Modules.pullbackComp τX (t σ)).inv.app M ≫
        (Scheme.Modules.pullback τX).map (p σ) ≫ Θ.hom =
      (Scheme.Modules.pullbackCongr (hc σ)).hom.app M ≫
        (Scheme.Modules.pullbackComp (t σ) τX).inv.app M ≫
        (Scheme.Modules.pullback (t σ)).map Θ.hom ≫ p' σ) :
    Nonempty ((descF Q.q.left (action Q)).obj ((Stacks.Modules.pullbackQcoh τY).obj N) ≅ E') :=
  RamanujanWeil.C11.descF_pull_iso_X Q.q.left (action Q) X' hX τX τY w t ht hc N E E' ε M M' hM hM'
    Θ p p' hp hp' hΘ

end RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  Stacks.Zeta RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil
  Stacks.Tag01VSPullbackTensor RamanujanWeil.Arith.Deuring.Geom.G6
  RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois Stacks.Descent

open scoped Classical

attribute [local instance] constModObj

set_option linter.unusedSectionVars false

/-- `t_c ≫ q = q ≫ t_{c q}` for a homomorphism `q`. -/
theorem translate_comp_hom' {k : Type u} [Field k] {X Y : Over (Spec (.of k))} [GrpObj X]
    [GrpObj Y] [IsCommMonObj X] [IsCommMonObj Y] (qh : X ⟶ Y) [IsMonHom qh] (c : 𝟙_ _ ⟶ X) :
    (translate c).hom ≫ qh = qh ≫ (translate (c ≫ qh)).hom := by
  rw [comp_translate_hom]
  change ((toUnit X ≫ c) * 𝟙 X) ≫ qh = _
  rw [MonObj.mul_comp, Category.id_comp, Category.assoc]

variable {K : Type u} [Field K] [Fintype K] {W₀ W₁ : WeierstrassCurve K} [W₀.IsElliptic]
  [W₁.IsElliptic] {S : Jac.JacSite W₀} {S₁ : Jac.JacSite W₁} {ℓ : ℕ}
  (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S₁.J (ℓ ^ (n + 1))) (n : ℕ)
  (h : DGeomGaps W₀ S ℓ) (h₁ : DGeomGaps W₁ S₁ ℓ)
  (L : CentralExt.GraphLevel ((thetaFamilyOf W₀ S h).H n) ((thetaFamilyOf W₁ S₁ h₁).H n) (v n))
  (hN : 2 ≤ ℓ ^ (n + 1)) (LD : LineWithDivisor S.J.hom (DJ W₀ S (ℓ ^ (n + 1))))
  (LD₁ : LineWithDivisor S₁.J.hom (DJ W₁ S₁ (ℓ ^ (n + 1))))
  [Finite (Γ ℓ v n)] (Q : TranslationQuotient (constJ (Γ ℓ v n)))

instance isIso_Θy (y : Tor S.J (ℓ ^ (n + 1))) : IsIso (Θy v n h h₁ L hN LD LD₁ y) := by
  unfold Θy
  infer_instance

/-- The translation of `Q.B` by the image of `(y, 0)`. -/
abbrev transB (y : Tor S.J (ℓ ^ (n + 1))) : Q.B.left ⟶ Q.B.left :=
  (translate (lift (pt y) (pt (0 : Tor S₁.J (ℓ ^ (n + 1)))) ≫ Q.q)).hom.left

lemma transPair_q (y : Tor S.J (ℓ ^ (n + 1))) :
    transPair n y (0 : Tor S₁.J (ℓ ^ (n + 1))) ≫ Q.q.left = Q.q.left ≫ transB v n Q y :=
  congrArg CommaMorphism.left (translate_comp_hom' Q.q _)

theorem test_hc (y : Tor S.J (ℓ ^ (n + 1))) (g : Γ ℓ v n) :
    transPair n y 0 ≫ GaloisDescentData.twist (Γ ℓ v n) Q.q.left (action Q) g =
      GaloisDescentData.twist (Γ ℓ v n) Q.q.left (action Q) g ≫ transPair n y 0 :=
  transPair_twistG_comm v n y g

set_option maxHeartbeats 1600000 in
theorem test_C (y : Tor S.J (ℓ ^ (n + 1))) (g : Γ ℓ v n) :
    (Scheme.Modules.pullbackComp (transPair n y (0 : Tor S₁.J (ℓ ^ (n + 1)))) (twistG S S₁ v n g)).inv.app (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) ≫
      (Scheme.Modules.pullback (transPair n y (0 : Tor S₁.J (ℓ ^ (n + 1))))).map (prodG v n h h₁ L hN LD LD₁ g) ≫ Θy v n h h₁ L hN LD LD₁ y =
    (Scheme.Modules.pullbackCongr (transPair_twistG_comm v n y g)).hom.app (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) ≫
      (Scheme.Modules.pullbackComp (twistG S S₁ v n g) (transPair n y (0 : Tor S₁.J (ℓ ^ (n + 1))))).inv.app (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) ≫
      (Scheme.Modules.pullback (twistG S S₁ v n g)).map (Θy v n h h₁ L hN LD LD₁ y) ≫
      prodG v n h h₁ (L.conj (L.σ y)) hN LD LD₁ g :=
  prodHom_intertwine v n h h₁ L hN LD LD₁ y g

set_option maxHeartbeats 1600000 in
theorem test_C2 (y : Tor S.J (ℓ ^ (n + 1))) (g : Γ ℓ v n) :
    (Scheme.Modules.pullbackComp (transPair n y (0 : Tor S₁.J (ℓ ^ (n + 1)))) (twistG S S₁ v n g)).inv.app (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) ≫
      (Scheme.Modules.pullback (transPair n y (0 : Tor S₁.J (ℓ ^ (n + 1))))).map (prodG v n h h₁ L hN LD LD₁ g) ≫ (@asIso _ _ _ _ (Θy v n h h₁ L hN LD LD₁ y) (isIso_Θy v n h h₁ L hN LD LD₁ y)).hom =
    (Scheme.Modules.pullbackCongr (transPair_twistG_comm v n y g)).hom.app (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) ≫
      (Scheme.Modules.pullbackComp (twistG S S₁ v n g) (transPair n y (0 : Tor S₁.J (ℓ ^ (n + 1))))).inv.app (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) ≫
      (Scheme.Modules.pullback (twistG S S₁ v n g)).map (@asIso _ _ _ _ (Θy v n h h₁ L hN LD LD₁ y) (isIso_Θy v n h h₁ L hN LD LD₁ y)).hom ≫
      prodG v n h h₁ (L.conj (L.σ y)) hN LD LD₁ g :=
  test_C v n h h₁ L hN LD LD₁ y g

theorem twist_eq_twistG (g : Γ ℓ v n) :
    GaloisDescentData.twist (Γ ℓ v n) Q.q.left (action Q) g = twistG S S₁ v n g := rfl

theorem descDatum_φ_inv (g : Γ ℓ v n) :
    ((descDatum v n h h₁ L hN LD LD₁ Q).φ g).inv =
      (Scheme.Modules.pullbackCongr (twist_eq_twistG v n Q g)).hom.app _ ≫
        prodG v n h h₁ L hN LD LD₁ g :=
  (Category.id_comp _).symm

theorem descDatum_φ_inv_heq (L' : CentralExt.GraphLevel ((thetaFamilyOf W₀ S h).H n)
      ((thetaFamilyOf W₁ S₁ h₁).H n) (v n)) (g : Γ ℓ v n) :
    HEq ((descDatum v n h h₁ L' hN LD LD₁ Q).φ g).inv (prodG v n h h₁ L' hN LD LD₁ g) :=
  HEq.rfl

lemma transPair_q' (y : Tor S.J (ℓ ^ (n + 1))) :
    eqToHom (rfl : (S.J ⊗ S₁.J).left = pullback S.J.hom S₁.J.hom) ≫ transPair n y 0 ≫
      eqToHom (rfl : (S.J ⊗ S₁.J).left = pullback S.J.hom S₁.J.hom).symm ≫ Q.q.left =
      Q.q.left ≫ transB v n Q y := by
  simpa using transPair_q v n Q y

lemma twist_eq_twistG' (g : Γ ℓ v n) :
    GaloisDescentData.twist (Γ ℓ v n) Q.q.left (action Q) g =
      eqToHom (rfl : (S.J ⊗ S₁.J).left = pullback S.J.hom S₁.J.hom) ≫ twistG S S₁ v n g ≫
        eqToHom (rfl : (S.J ⊗ S₁.J).left = pullback S.J.hom S₁.J.hom).symm := by
  simpa using twist_eq_twistG v n Q g

set_option maxHeartbeats 1600000 in
/-- **(★) for translation.** -/
theorem descF_translate (N : (SheafOfModules.isQuasicoherent Q.B.left.ringCatSheaf).FullSubcategory)
    (ε : (descF Q.q.left (action Q)).obj N ≅ descDatum v n h h₁ L hN LD LD₁ Q)
    (y : Tor S.J (ℓ ^ (n + 1))) :
    Nonempty ((descF Q.q.left (action Q)).obj
        ((Stacks.Modules.pullbackQcoh (transB v n Q y)).obj N) ≅
      descDatum v n h h₁ (L.conj (L.σ y)) hN LD LD₁ Q) :=
  descF_pull_iso_QX Q (pullback S.J.hom S₁.J.hom) rfl (transPair n y 0) (transB v n Q y)
    (transPair_q' v n Q y) (twistG S S₁ v n) (twist_eq_twistG' v n Q)
    (transPair_twistG_comm v n y) N _ _ ε
    (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L)
    (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) HEq.rfl HEq.rfl
    (@asIso _ _ _ _ (Θy v n h h₁ L hN LD LD₁ y) (isIso_Θy v n h h₁ L hN LD LD₁ y))
    (prodG v n h h₁ L hN LD LD₁) (prodG v n h h₁ (L.conj (L.σ y)) hN LD LD₁)
    (descDatum_φ_inv_heq v n h h₁ hN LD LD₁ Q L) (descDatum_φ_inv_heq v n h h₁ hN LD LD₁ Q _)
    (test_C2 v n h h₁ L hN LD LD₁ y)

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge
