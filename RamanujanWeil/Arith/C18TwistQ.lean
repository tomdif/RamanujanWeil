import RamanujanWeil.Arith.C17Conj

/-!
# C18 — a twisted Frobenius of the level quotient moves `N` by a translation

`twist_iso_translate`: if `ψ_Q` on `Q.B` is covered by `ψ_A = ΨJ ×_F ΨJ'`, then
`ψ_Q^*N ≅ t^*N` for a translation `t` of `Q.B` (descent of `L ⊠ L'`, full faithfulness).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Descent MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.C11

open RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois

variable {G : Type*} [Group G] [Finite G] {X Y : Scheme.{u}} (f : X ⟶ Y)
  (a : Gᵐᵒᵖ →* Aut (Over.mk f))

/-- `pullDatum` with the source module given by an explicit equal module `M₀`. -/
abbrev pullDatumM (τX : X ⟶ X) (τY : Y ⟶ Y) (w : τX ≫ f = f ≫ τY)
    (N : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory)
    (E : GaloisDescentData G f a) (ε : (descF f a).obj N ≅ E) (M₀ : X.Modules) (h : E.module = M₀)
    (M : X.Modules) (hM : M.IsQuasicoherent) (Ξ : (Scheme.Modules.pullback τX).obj M₀ ≅ M) :
    GaloisDescentData G f a :=
  pullDatum f a τX τY w N E ε M hM ((Scheme.Modules.pullback τX).mapIso (eqToIso h) ≪≫ Ξ)

theorem descF_pull_pullDatumM (τX : X ⟶ X) (τY : Y ⟶ Y) (w : τX ≫ f = f ≫ τY)
    (N : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory)
    (E : GaloisDescentData G f a) (ε : (descF f a).obj N ≅ E) (M₀ : X.Modules) (h : E.module = M₀)
    (M : X.Modules) (hM : M.IsQuasicoherent) (Ξ : (Scheme.Modules.pullback τX).obj M₀ ≅ M) :
    Nonempty ((descF f a).obj ((Stacks.Modules.pullbackQcoh τY).obj N) ≅
      pullDatumM f a τX τY w N E ε M₀ h M hM Ξ) :=
  descF_pull_pullDatum f a τX τY w N E ε M hM _

/-- The pulled-back datum, packaged. -/
theorem exists_pull_datum (τX : X ⟶ X) (τY : Y ⟶ Y) (w : τX ≫ f = f ≫ τY)
    (N : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory)
    (E : GaloisDescentData G f a) (ε : (descF f a).obj N ≅ E) (M₀ : X.Modules) (h : E.module = M₀)
    (M : X.Modules) (hM : M.IsQuasicoherent) (Ξ : (Scheme.Modules.pullback τX).obj M₀ ≅ M) :
    ∃ D' : GaloisDescentData G f a, D'.module = M ∧
      Nonempty ((descF f a).obj ((Stacks.Modules.pullbackQcoh τY).obj N) ≅ D') :=
  ⟨_, rfl, descF_pull_pullDatumM f a τX τY w N E ε M₀ h M hM Ξ⟩

end RamanujanWeil.C11

namespace RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois

open RamanujanWeil.Arith.Deuring.Geom.G6

attribute [local instance] constModObj

/-- `exists_pull_datum` over a generic translation quotient. -/
theorem exists_pull_datum_Q {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]
    [IsCommMonObj A] {H : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ A)} [Finite H]
    (Q : TranslationQuotient (constJ H)) (τX : A.left ⟶ A.left) (τY : Q.B.left ⟶ Q.B.left)
    (w : τX ≫ Q.q.left = Q.q.left ≫ τY)
    (N : (SheafOfModules.isQuasicoherent Q.B.left.ringCatSheaf).FullSubcategory)
    (E : GaloisDescentData H Q.q.left (action Q)) (ε : (descF Q.q.left (action Q)).obj N ≅ E)
    (M₀ : A.left.Modules) (h : E.module = M₀) (M : A.left.Modules) (hM : M.IsQuasicoherent)
    (Ξ : (Scheme.Modules.pullback τX).obj M₀ ≅ M) :
    ∃ D' : GaloisDescentData H Q.q.left (action Q), D'.module = M ∧
      Nonempty ((descF Q.q.left (action Q)).obj ((Stacks.Modules.pullbackQcoh τY).obj N) ≅ D') :=
  RamanujanWeil.C11.exists_pull_datum Q.q.left (action Q) τX τY w N E ε M₀ h M hM Ξ

end RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois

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

theorem descDatum_module :
    (descDatum v n h h₁ L hN LD LD₁ Q).module = externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L :=
  rfl

set_option maxHeartbeats 30000000 in
/-- **A twisted Frobenius of `Q.B` moves `N` by a translation.** -/
theorem twist_iso_translate [Finite (Tor S.J (ℓ ^ (n + 1)))]
    (N : (SheafOfModules.isQuasicoherent Q.B.left.ringCatSheaf).FullSubcategory)
    (ε : (descF Q.q.left (action Q)).obj N ≅ descDatum v n h h₁ L hN LD LD₁ Q)
    (ψQ : Q.B.left ⟶ Q.B.left) (w : (ψA S S₁).hom ≫ Q.q.left = Q.q.left ≫ ψQ) :
    ∃ y : Tor S.J (ℓ ^ (n + 1)), Nonempty ((Stacks.Modules.pullbackQcoh ψQ).obj N ≅
      (Stacks.Modules.pullbackQcoh (transB v n Q y)).obj N) := by
  haveI : IsFinite Q.q.left :=
    ((Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
      Q.q.left).mp Q.finiteLocallyFree).1
  haveI : Etale Q.q.left := etale_q Q
  haveI : Surjective Q.q.left := Q.surjective
  have hΞ : Nonempty ((Scheme.Modules.pullback (ψA S S₁).hom).obj
      (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) ≅
      externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) :=
    exists_Ξ (N := ℓ ^ (n + 1)) S S₁ LD LD₁
  obtain ⟨Ξ⟩ := hΞ
  have hqc : (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L).IsQuasicoherent := by
    haveI := isQuasicoherent_LD LD
    haveI := isQuasicoherent_LD LD₁
    exact isQuasicoherent_externalTensorProduct _ _ _ _
  obtain ⟨D', hm, ⟨e1⟩⟩ := exists_pull_datum_Q Q (ψA S S₁).hom
    ψQ w N (descDatum v n h h₁ L hN LD LD₁ Q) ε (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L)
    (descDatum_module v n h h₁ L hN LD LD₁ Q) (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L)
    hqc Ξ
  obtain ⟨χ, hχ⟩ := exists_twistChar_eq v n h h₁ L hN LD LD₁ Q D' hm
  obtain ⟨y, hy⟩ := exists_conj_descDatum v n h h₁ L hN LD LD₁ Q χ
  obtain ⟨e2⟩ := descF_translate v n h h₁ L hN LD LD₁ Q N ε y
  exact ⟨y, ⟨(descF Q.q.left (action Q)).preimageIso
    (e1 ≪≫ eqToIso (hχ.symm.trans hy) ≪≫ e2.symm)⟩⟩

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge
