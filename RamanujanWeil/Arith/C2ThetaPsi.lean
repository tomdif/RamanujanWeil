import RamanujanWeil.Arith.DeuringG7FrobCentral
import RamanujanWeil.Arith.C2PsiFin
import RamanujanWeil.Arith.DeligneFrontierTheta
import RamanujanWeil.Arith.C3LangB

/-!
# C2 — the Θ Props for Frobenius-stable polarizations

* `IsThetaCurveΨ B πB q incl`: `incl` is a translate of `Z(t)` for a principal `L` with
  `ψ^*L ≅ t_c^*L` for every twist `ψ`.
* `ThetaDichotomyΨ`: a principal Frobenius-stable polarization of a level quotient yields a
  genus-2 theta curve *of a Frobenius-stable polarization*, or a product.
* `ThetaFrobStableΨ`: a theta curve of a Frobenius-stable polarization has a `ψ`-stable translate.
* `thetaJacobianModelΨ_of_gaps`, `deligneBound_of_thetaΨ`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ModuliEllipticCurves AlgebraicGeometry.ModuliEllipticCurves.Weierstrass Stacks.Groupoids
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

open RamanujanWeil.Arith.Deuring.Geom RamanujanWeil.Arith.Deuring.Geom.Jac
  RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin

attribute [local instance] RamanujanWeil.Ihara.fact_ringChar_prime

variable (K : Type u) [Field K] [Fintype K]

variable {K} in
/-- **A theta curve of a Frobenius-stable principal polarization.** -/
def IsThetaCurveΨ (B : Over (Spec (.of (AlgebraicClosure K)))) [GrpObj B] (πB : B ⟶ B)
    {X : Scheme.{u}} (incl : X ⟶ B.left) : Prop :=
  letI : B.left.Over (Spec (.of (AlgebraicClosure K))) := ⟨B.hom⟩
  ∃ (L : B.left.Modules) (_ : Stacks.Ample.IsInvertibleModule B.left L),
    Stacks.Ample.IsAmple B.left L ∧
    (letI := Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule
      (AlgebraicClosure K) B.left L
     Module.finrank (AlgebraicClosure K) Γ(L, ⊤) = 1) ∧
    (∀ ψ : B.left ≅ B.left, IsTwist πB ψ →
      ∃ c : Pt B, Nonempty ((Scheme.Modules.pullback ψ.hom).obj L ≅
        (Scheme.Modules.pullback (LevelDescent.transl c).left).obj L)) ∧
    ∃ (t : Γ(L, ⊤)) (_ : t ≠ 0) (b : Pt B)
      (j : X ≅ (Stacks.RegularSectionSequence.zeroScheme B.left L t).subscheme),
      incl = j.hom ≫ (Stacks.RegularSectionSequence.zeroScheme B.left L t).subschemeι ≫
        (transl b).left

/-- **Θ, geometric, Frobenius-stable (named).** -/
def ThetaDichotomyΨ : Prop :=
  ∀ (B : Over (Spec (.of (AlgebraicClosure K)))) [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) B] (πB : B ⟶ B) [IsMonHom πB]
    (E E' : Over (Spec (.of (AlgebraicClosure K)))) [GrpObj E] [GrpObj E']
    [AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) E]
    [AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) E'],
    abelianVarietyDimension E = 1 → abelianVarietyDimension E' = 1 →
    ∀ (f : E ⊗ E' ⟶ B), IsMonHom f → Surjective f.left →
      {x : Pt (E ⊗ E') | x ≫ f = 1}.Finite →
      LevelDescent.PrincipallyPolarizedTw B πB →
      (∃ T : ThetaCurveGeom B, IsThetaCurveΨ B πB T.incl) ∨
        ∃ (C₁ C₂ : Over (Spec (.of (AlgebraicClosure K)))) (_ : GrpObj C₁) (_ : GrpObj C₂)
          (_ : AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) C₁)
          (_ : AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) C₂),
          abelianVarietyDimension C₁ = 1 ∧ abelianVarietyDimension C₂ = 1 ∧
          ∃ e : B ≅ C₁ ⊗ C₂, IsMonHom e.hom

/-- **Θ, Frobenius, for Frobenius-stable polarizations (named).** -/
def ThetaFrobStableΨ : Prop :=
  ∀ (B : Over (Spec (.of (AlgebraicClosure K)))) [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) B]
    (πB : B ⟶ B) [IsMonHom πB] (ψ : B.left ≅ B.left), IsTwist πB ψ → FrobDefined B ψ →
    (∀ x : Pt B, ∃ y : Pt B, (y ≫ πB) * y⁻¹ = x) →
    ∀ T : ThetaCurveGeom B, IsThetaCurveΨ B πB T.incl →
      ∃ (T' : ThetaCurveGeom B) (Ψ : T'.X ⟶ T'.X), IsIso Ψ ∧ Ψ ≫ T'.incl = T'.incl ≫ ψ.hom

variable {K}

open PrincipalFin in
/-- **Θ + J for Frobenius-stable polarizations, from the Ψ-gaps.** -/
theorem thetaJacobianModelΨ_of_gaps (hΘ : ThetaDichotomyΨ K) (hS : ThetaFrobStableΨ K)
    (hJ : ThetaAlbanese K) : ThetaJacobianModelΨ K := by
  intro W W' _ _ S S' ht hp hlt ℓ hℓ hodd hk v hv G n hPP
  obtain ⟨ψ, hψ⟩ := exists_twist S S' hℓ hk v hv (G n)
  have hdef : FrobDefined (G n).B ψ :=
    frobDefined_of_central hψ (FrobCentral.absFrobEpi K (G n).B)
      (FrobCentral.frobeniusCentral K W W' S S' ht hp hlt ℓ hℓ hodd hk v hv n (G n))
  have := isAbelianVariety_tensor S.J S'.J
  have hfin : {x : Pt (S.J ⊗ S'.J) | x ≫ (G n).q = 1}.Finite := by
    have := finite_Γ (E := S.J) (E' := S'.J) ℓ v hℓ hk n
    have h : {x : Pt (S.J ⊗ S'.J) | x ≫ (G n).q = 1} = ((Γ ℓ v n : Subgroup _) : Set _) :=
      Set.ext fun x => (G n).ker x
    rw [h]
    exact Set.toFinite _
  rcases hΘ (G n).B ((G n).πB S.π S'.π hv) S.J S'.J S.dim_J S'.dim_J (G n).q inferInstance
    (G n).surj hfin hPP with hTheta | hProd
  · obtain ⟨T, hT⟩ := hTheta
    left
    obtain ⟨T', Ψ, hΨi, hΨ⟩ := hS (G n).B ((G n).πB S.π S'.π hv) ψ hψ hdef
      (lang_πB S S' ht hlt hℓ hk v hv (G n)) T hT
    exact ⟨{
      X := T'.X
      s := T'.incl ≫ (G n).B.hom
      isCurve := T'.isCurve
      geomIrred := T'.geomIrred
      smooth := T'.smooth
      proper := T'.proper
      projVar := T'.projVar
      projMor := T'.projMor
      genus_eq := T'.genus_eq
      Ψ := Ψ
      isIso_Ψ := hΨi
      hΨ := T'.hΨ hΨ hψ.base
      σ := T'.σ
      hσ := T'.hσ
      jac := hJ (G n).B ((G n).πB S.π S'.π hv) ψ hψ T' Ψ hΨi hΨ }⟩
  · rcases hProd with ⟨C₁, C₂, _, _, _, _, h₁, h₂, e, he⟩
    right
    exact prodJacModel_of_prodIso hψ hdef h₁ h₂ e

/-- **Deligne's bound from `LevelSectionDescentΨ` and the three Ψ-Θ Props.** -/
theorem deligneBound_of_thetaΨ (h : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 1 ≤ n →
      letI : Fintype (GaloisField p n) := Fintype.ofFinite _
      LevelDescent.LevelSectionDescentTw (GaloisField p n) ∧
      ThetaDichotomyΨ (GaloisField p n) ∧ ThetaFrobStableΨ (GaloisField p n) ∧
      ThetaAlbanese (GaloisField p n)) :
    RamanujanTau.DeligneBound :=
  LevelDescent.deligneBound_of_Ψ fun p _ n hn => by
    letI : Fintype (GaloisField p n) := Fintype.ofFinite _
    obtain ⟨hL, hΘ, hS, hJ⟩ := h p n hn
    exact ⟨DGeom.dGeomGapsAll_of_bridge DGeom.PicBridge.picClassBridgeAll, hL,
      PrincipalFin.principalFinitenessΨ_of_thetaJacobianModelΨ
        (thetaJacobianModelΨ_of_gaps hΘ hS hJ)
        (Genus2Descent.Rigid.genus2FrobDescent (GaloisField p n))⟩

end RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

