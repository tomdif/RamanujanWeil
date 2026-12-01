import RamanujanWeil.Arith.TIface1_Level

/-!
# TIface2 — the level-quotient Θ interface and the rewired chain to Deligne

* `thetaFrobStableΨ_tied` (R2): `C3FrobStable.thetaFrobStableΨ`, keeping the polarization `L`,
  the section `t` and the zero-scheme isomorphism attached to the stable translate.
* `ThetaDichotomyLvl` (R1): on a level quotient with its level polarization `P`, the zero
  scheme of a nonzero section of `P.L` is (up to translation) a genus-2 theta curve, or `G.B` is
  a product of two elliptic curves.
* `ThetaAlbaneseLvl` (R3): a `ψ`-stable translate of `Z(t)`, `t ∈ Γ(P.L)`, is the Jacobian.
  `thetaAlbaneseLvl_of : ThetaAlbanese K → ThetaAlbaneseLvl K`.
* `thetaJacobianModelLvl_of_gaps`, `principalFinitenessLvl_of_thetaJacobianModelLvl`,
  `thetaDescentFiniteness_of_lvl`, `deligneBound_of_lvl'` (with `LevelSectionDescentLvl` as a
  hypothesis; it is discharged in `TIface3_LevelProof`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory Stacks.Frobenius Stacks.PicardFunctor
open AlgebraicGeometry.ModuliEllipticCurves AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
  Stacks.Groupoids
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.LevelIface

open RamanujanWeil.Arith.Deuring.Geom RamanujanWeil.Arith.Deuring.Geom.Jac
  RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin
  RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ
  RamanujanWeil.Arith.Deuring.Descent RamanujanWeil.Arith.Deuring.Geom.G7.PrincipalFin
  RamanujanWeil.Ihara RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

attribute [local instance] RamanujanWeil.Ihara.fact_ringChar_prime

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K]

/-! ### R2: the stable translate, tied to `L` and `t` -/

/-- **`ThetaFrobStableΨ`, tied.** The `ψ`-stable translate is again a translate of the zero
scheme of the *same* section `t` of the *same* `L`. -/
theorem thetaFrobStableΨ_tied {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) B]
    (πB : B ⟶ B) [IsMonHom πB] (ψ : B.left ≅ B.left) (hψ : IsTwist πB ψ)
    (hLang : ∀ x : Pt B, ∃ y : Pt B, (y ≫ πB) * y⁻¹ = x)
    (L : B.left.Modules) (hLinv : Stacks.Ample.IsInvertibleModule B.left L)
    (hamp : AmpleOver B L hLinv) (hfin : H0One B L)
    (hcompat : ∀ ψ : B.left ≅ B.left, IsTwist πB ψ →
      ∃ c : Pt B, Nonempty ((Scheme.Modules.pullback ψ.hom).obj L ≅
        (Scheme.Modules.pullback (LevelDescent.transl c).left).obj L))
    (t : Γ(L, ⊤)) (ht0 : t ≠ 0) (b : Pt B) (T : ThetaCurveGeom B)
    (j : T.X ≅ (Stacks.RegularSectionSequence.zeroScheme B.left L t).subscheme)
    (hincl : T.incl = j.hom ≫ (Stacks.RegularSectionSequence.zeroScheme B.left L t).subschemeι ≫
      (transl b).left) :
    ∃ (T' : ThetaCurveGeom B) (Ψ : T'.X ⟶ T'.X) (y : Pt B)
      (j' : T'.X ≅ (Stacks.RegularSectionSequence.zeroScheme B.left L t).subscheme),
      IsIso Ψ ∧ Ψ ≫ T'.incl = T'.incl ≫ ψ.hom ∧
      T'.incl = j'.hom ≫ (Stacks.RegularSectionSequence.zeroScheme B.left L t).subschemeι ≫
        (transl y).left := by
  letI : B.left.Over (Spec (.of (AlgebraicClosure K))) := ⟨B.hom⟩
  obtain ⟨c, ⟨e⟩⟩ := hcompat ψ hψ
  haveI hFE : Epi (FX B) := FrobCentral.absFrobEpi K B
  haveI : Epi πB.left := by
    have : πB.left = FX B ≫ inv ψ.hom := by rw [← hψ.π_ψ, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
    rw [this]; infer_instance
  obtain ⟨y, hy⟩ := hLang c
  set τ := (G6.translate y).hom.left with hτ
  set τi := (G6.translate y⁻¹).hom.left with hτi
  have hτinv : τ ≫ τi = 𝟙 _ := by
    rw [hτ, hτi, ← Over.comp_left, ← G6.translate_mul_hom, mul_inv_cancel, translate_one_hom',
      Over.id_left]
  have hτinv' : τi ≫ τ = 𝟙 _ := by
    rw [hτ, hτi, ← Over.comp_left, ← G6.translate_mul_hom, inv_mul_cancel, translate_one_hom',
      Over.id_left]
  haveI : IsIso τ := ⟨⟨τi, hτinv, hτinv'⟩⟩
  haveI : IsIso τi := ⟨⟨τ, hτinv', hτinv⟩⟩
  set φ := τ ≫ ψ.hom ≫ τi with hφ
  set w := y * (y⁻¹ ≫ πB) with hw
  have hφeq : φ = (G6.translate w).hom.left ≫ ψ.hom := conj_twist_eq πB ψ hψ y
  have hwc : (G6.translate w).hom.left ≫ (LevelDescent.transl c).left = 𝟙 _ := by
    rw [levelTransl_eq_translate, ← Over.comp_left, ← G6.translate_mul_hom]
    have : w * c = 1 := by
      rw [hw, ← hy, GrpObj.inv_comp]
      rw [show y * (y ≫ πB)⁻¹ * ((y ≫ πB) * y⁻¹) = (y * y⁻¹) * ((y ≫ πB)⁻¹ * (y ≫ πB)) by
        ac_rfl, mul_inv_cancel, inv_mul_cancel, one_mul]
    rw [this, translate_one_hom', Over.id_left]
  let tw := (G6.translate w).hom.left
  let E : (Scheme.Modules.pullback φ).obj L ≅ (Scheme.Modules.pullback (𝟙 B.left)).obj L :=
    (Scheme.Modules.pullbackCongr hφeq).app L ≪≫
      ((Scheme.Modules.pullbackComp tw ψ.hom).app L).symm ≪≫
      (Scheme.Modules.pullback tw).mapIso e ≪≫
      (Scheme.Modules.pullbackComp tw (LevelDescent.transl c).left).app L ≪≫
      (Scheme.Modules.pullbackCongr hwc).app L
  haveI := hLinv
  have hcom : (RamanujanWeil.C3.ZS B.left L t).comap φ = RamanujanWeil.C3.ZS B.left L t := by
    have := RamanujanWeil.C3.comap_zeroScheme_eq_of_iso (AlgebraicClosure K) L hfin φ (𝟙 _) E t
      ht0
    rwa [Scheme.IdealSheafData.comap_id] at this
  obtain ⟨Ψ₀, hΨ₀i, hΨ₀⟩ := RamanujanWeil.C3.exists_restrict_iso _ φ hcom
  set iZ := (Stacks.RegularSectionSequence.zeroScheme B.left L t).subschemeι
  have hτB : ∀ a : Pt B, (transl a).left ≫ B.hom = B.hom := fun a => Over.w (transl a)
  have hy' : (transl y).left = τ := by rw [transl_eq_translate]
  have hB : (j.hom ≫ iZ ≫ (transl y).left) ≫ B.hom = T.incl ≫ B.hom := by
    rw [hincl]
    simp only [Category.assoc, hτB]
  refine ⟨{
    X := T.X
    incl := j.hom ≫ iZ ≫ (transl y).left
    isTheta := ⟨L, hLinv, hamp, hfin, t, ht0, y, j, rfl⟩
    isCurve := by rw [hB]; exact T.isCurve
    geomIrred := by rw [hB]; exact T.geomIrred
    smooth := by rw [hB]; exact T.smooth
    proper := by rw [hB]; exact T.proper
    projVar := by rw [hB]; exact T.projVar
    projMor := by rw [hB]; exact T.projMor
    genus_eq := by rw [hB]; exact T.genus_eq
    σ := T.σ
    hσ := by rw [hB]; exact T.hσ }, j.hom ≫ Ψ₀ ≫ j.inv, y, j, inferInstance, ?_, rfl⟩
  change (j.hom ≫ Ψ₀ ≫ j.inv) ≫ j.hom ≫ iZ ≫ (transl y).left =
    (j.hom ≫ iZ ≫ (transl y).left) ≫ ψ.hom
  rw [hy']
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hΨ₀, hφ]
  simp only [Category.assoc, hτinv', Category.comp_id]

/-! ### R1, R3: the level-quotient Props -/

variable (K)

/-- **Θ, geometric, on level quotients, tied to the level polarization (named).** For the level
quotient `G.B = (J × J')/Γ_n` with its level polarization `P` (`q^*P.L ≅ 𝒪(N·O) ⊠ 𝒪(N·O')`):
some nonzero section `t` of `P.L` has zero scheme which, translated by `b`, is a genus-2 theta
curve `T`; or `G.B` is a product of two elliptic curves. -/
def ThetaDichotomyLvl : Prop :=
  ∀ (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic] (S : Jac.JacSite W)
    (S' : Jac.JacSite W'), traceOfFrob W' = traceOfFrob W →
    ¬ (ringChar K : ℤ) ∣ traceOfFrob W → traceOfFrob W ^ 2 < 4 * (Nat.card K : ℤ) →
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → IsUnit (ℓ : AlgebraicClosure K) →
      ∀ (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1)))
        (hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)) (n : ℕ)
        (G : Glue (Γ ℓ v n)) (P : LevelPolarization S S' v hv n G),
        (haveI := P.inv
         ∃ (t : Γ(P.L, ⊤)) (_ : t ≠ 0) (b : Pt G.B) (T : ThetaCurveGeom G.B)
           (j : T.X ≅ (Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subscheme),
           T.incl = j.hom ≫
             (Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subschemeι ≫
             (transl b).left) ∨
        ∃ (C₁ C₂ : Over (Spec (.of (AlgebraicClosure K)))) (_ : GrpObj C₁) (_ : GrpObj C₂)
          (_ : AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) C₁)
          (_ : AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) C₂),
          abelianVarietyDimension C₁ = 1 ∧ abelianVarietyDimension C₂ = 1 ∧
          ∃ e : G.B ≅ C₁ ⊗ C₂, IsMonHom e.hom

/-- **J on level quotients, tied to the level polarization (named).** A `ψ`-stable genus-2
curve `T ⊆ G.B` which is a translate of `Z(t)`, `0 ≠ t ∈ Γ(P.L)`, has `(G.B, π_B)` as its
Jacobian with Frobenius `F_Ψ`, `Ψ = ψ|_T`. -/
def ThetaAlbaneseLvl : Prop :=
  ∀ (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic] (S : Jac.JacSite W)
    (S' : Jac.JacSite W'), traceOfFrob W' = traceOfFrob W →
    ¬ (ringChar K : ℤ) ∣ traceOfFrob W → traceOfFrob W ^ 2 < 4 * (Nat.card K : ℤ) →
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → IsUnit (ℓ : AlgebraicClosure K) →
      ∀ (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1)))
        (hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)) (n : ℕ)
        (G : Glue (Γ ℓ v n)) (P : LevelPolarization S S' v hv n G)
        (ψ : G.B.left ≅ G.B.left) (hψ : IsTwist (G.πB S.π S'.π hv) ψ), FrobDefined G.B ψ →
        (haveI := P.inv
         ∀ (t : Γ(P.L, ⊤)), t ≠ 0 → ∀ (y : Pt G.B) (T : ThetaCurveGeom G.B)
           (j : T.X ≅ (Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subscheme),
           T.incl = j.hom ≫ (Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subschemeι ≫
             (transl y).left →
           ∀ (Ψ : T.X ⟶ T.X), IsIso Ψ → ∀ h : Ψ ≫ T.incl = T.incl ≫ ψ.hom,
             IsJacobianOf K (T.incl ≫ G.B.hom) Ψ (T.hΨ h hψ.base) T.σ T.hσ G.B
               (G.πB S.π S'.π hv))

/-- **Θ + J on level quotients with their level polarization (named).** -/
def ThetaJacobianModelLvl : Prop :=
  ∀ (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic] (S : Jac.JacSite W)
    (S' : Jac.JacSite W'), traceOfFrob W' = traceOfFrob W →
    ¬ (ringChar K : ℤ) ∣ traceOfFrob W → traceOfFrob W ^ 2 < 4 * (Nat.card K : ℤ) →
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → IsUnit (ℓ : AlgebraicClosure K) →
      ∀ (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1)))
        (hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)) (n : ℕ)
        (G : Glue (Γ ℓ v n)), LevelPolarization S S' v hv n G →
        Nonempty (Genus2JacModel K G.B (G.πB S.π S'.π hv)) ∨
          Nonempty (ProdJacModel K G.B (G.πB S.π S'.π hv))

/-- **Θ + J + C on level quotients with their level polarizations (named).** -/
def PrincipalFinitenessLvl : Prop :=
  ∀ (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic] (S : Jac.JacSite W)
    (S' : Jac.JacSite W'), traceOfFrob W' = traceOfFrob W →
    ¬ (ringChar K : ℤ) ∣ traceOfFrob W → traceOfFrob W ^ 2 < 4 * (Nat.card K : ℤ) →
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → IsUnit (ℓ : AlgebraicClosure K) →
      ∀ (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1)))
        (hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)) (G : ∀ n, Glue (Γ ℓ v n)),
        (∀ n, Nonempty (LevelPolarization S S' v hv n (G n))) →
        ∃ n m, n ≠ m ∧ ∃ e : (G n).B ≅ (G m).B,
          IsMonHom e.hom ∧ e.hom ≫ (G m).πB S.π S'.π hv = (G n).πB S.π S'.π hv ≫ e.hom

variable {K}

/-- `ThetaAlbanese` (all abelian varieties, all theta curves) implies the level version. -/
theorem thetaAlbaneseLvl_of (h : ThetaAlbanese K) : ThetaAlbaneseLvl K := by
  intro W W' _ _ S S' _ _ _ ℓ _ _ _ v hv n G P ψ hψ _ _ _ y T _ _ Ψ hΨ hh
  exact h G.B (G.πB S.π S'.π hv) ψ hψ T Ψ hΨ hh

/-! ### The rewired chain -/

/-- **Θ + J on level quotients from the two level Props** (`ThetaFrobStable` is proved). -/
theorem thetaJacobianModelLvl_of_gaps (hΘ : ThetaDichotomyLvl K) (hJ : ThetaAlbaneseLvl K) :
    ThetaJacobianModelLvl K := by
  intro W W' _ _ S S' ht hp hlt ℓ hℓ hodd hk v hv n G P
  obtain ⟨ψ, hψ⟩ := exists_twist S S' hℓ hk v hv G
  have hdef : FrobDefined G.B ψ :=
    frobDefined_of_central hψ (FrobCentral.absFrobEpi K G.B)
      (FrobCentral.frobeniusCentral K W W' S S' ht hp hlt ℓ hℓ hodd hk v hv n G)
  rcases hΘ W W' S S' ht hp hlt ℓ hℓ hodd hk v hv n G P with hTheta | hProd
  · haveI := P.inv
    obtain ⟨t, ht0, b, T, j, hincl⟩ := hTheta
    left
    obtain ⟨T', Ψ, y, j', hΨi, hΨ, hincl'⟩ := thetaFrobStableΨ_tied (G.πB S.π S'.π hv) ψ hψ
      (lang_πB S S' ht hlt hℓ hk v hv G) P.L P.inv P.amp P.h0 P.tw t ht0 b T j hincl
    exact ⟨{
      X := T'.X
      s := T'.incl ≫ G.B.hom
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
      jac := hJ W W' S S' ht hp hlt ℓ hℓ hodd hk v hv n G P ψ hψ hdef t ht0 y T' j' hincl' Ψ
        hΨi hΨ }⟩
  · rcases hProd with ⟨C₁, C₂, _, _, _, _, h₁, h₂, e, he⟩
    right
    exact prodJacModel_of_prodIso hψ hdef h₁ h₂ e

/-- The pigeonhole of `principalFinitenessΨ_of_thetaJacobianModelΨ`, for any family of models. -/
theorem exists_equiv_of_models (hD : Genus2FrobDescent K)
    {W W' : WeierstrassCurve K} [W.IsElliptic] [W'.IsElliptic] (S : Jac.JacSite W)
    (S' : Jac.JacSite W') {ℓ : ℕ}
    (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1)))
    (hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)) (G : ∀ n, Glue (Γ ℓ v n))
    (hM : ∀ n, Nonempty (Genus2JacModel K (G n).B ((G n).πB S.π S'.π hv)) ∨
      Nonempty (ProdJacModel K (G n).B ((G n).πB S.π S'.π hv))) :
    ∃ n m, n ≠ m ∧ ∃ e : (G n).B ≅ (G m).B,
      IsMonHom e.hom ∧ e.hom ≫ (G m).πB S.π S'.π hv = (G n).πB S.π S'.π hv ≫ e.hom := by
  have := finite_weierstrassCurve K
  have key : ∀ n, ∃ i : Genus2.HypModel K ⊕ (WeierstrassCurve K × WeierstrassCurve K),
      Sum.elim
        (fun a => ∃ (M : Genus2JacModel K (G n).B ((G n).πB S.π S'.π hv)) (C : Genus2Curve K)
          (β : M.X ≅ fieldBaseChange (Over.mk C.t) (AlgebraicClosure K)),
          β.hom ≫ pullback.snd C.t (specAlgebraMap K (AlgebraicClosure K)) = M.s ∧
          β.hom ≫ galoisBaseChange (Over.mk C.t) (AlgebraicClosure K)
            (Jac.JacSite.frob (k := K)) = M.Ψ ≫ β.hom ∧
          letI := C.isCurve
          letI := functionFieldAlgebra K C.t
          Nonempty (C.Y.functionField ≃ₐ[K] a.FunField))
        (fun w => ∃ M : ProdJacModel K (G n).B ((G n).πB S.π S'.π hv),
          M.W₁ = w.1 ∧ M.W₂ = w.2) i := by
    intro n
    rcases hM n with hM | hM
    · have M := Classical.choice hM
      have := M.isCurve; have := M.geomIrred; have := M.smooth; have := M.proper
      have := M.isIso_Ψ
      obtain ⟨C, β, hβ₁, hβ₂⟩ := hD M.X M.s M.genus_eq M.Ψ M.hΨ
      have := C.isCurve; have := C.smooth; have := C.proper; have := C.geomIrred
      obtain ⟨a, ha⟩ := Genus2.Pencil.genus2ModelExistence (K := K) C.Y C.t C.genus_eq
      exact ⟨Sum.inl a, M, C, β, hβ₁, hβ₂, ha⟩
    · have M := Classical.choice hM
      exact ⟨Sum.inr (M.W₁, M.W₂), M, rfl, rfl⟩
  choose inv hinv using key
  obtain ⟨n, m, hnm, heq⟩ := Finite.exists_ne_map_eq_of_infinite inv
  refine ⟨n, m, hnm, ?_⟩
  have hn := hinv n
  have hm := hinv m
  rw [heq] at hn
  rcases hi : inv m with a | w
  · rw [hi] at hn hm
    obtain ⟨M, C, β, hβ₁, hβ₂, ⟨eC⟩⟩ := hn
    obtain ⟨M', C', β', hβ₁', hβ₂', ⟨eC'⟩⟩ := hm
    have := C.isCurve; have := C.smooth; have := C.proper
    have := C'.isCurve; have := C'.smooth; have := C'.proper
    obtain ⟨φ, hφ⟩ := Genus2.exists_iso_of_hypModel C.t C'.t (Genus2.isRegular_of_smooth_field C.t)
      (Genus2.isRegular_of_smooth_field C'.t) a eC eC'
    exact exists_equivIso_of_genus2 M M' C C' β hβ₁ hβ₂ β' hβ₁' hβ₂' φ hφ
  · rw [hi] at hn hm
    obtain ⟨M, h₁, h₂⟩ := hn
    obtain ⟨M', h₁', h₂'⟩ := hm
    exact exists_equivIso_of_prod M M' (h₁.trans h₁'.symm) (h₂.trans h₂'.symm)

theorem principalFinitenessLvl_of_thetaJacobianModelLvl (hΘ : ThetaJacobianModelLvl K)
    (hD : Genus2FrobDescent K) : PrincipalFinitenessLvl K := by
  intro W W' _ _ S S' ht hp hlt ℓ hℓ hodd hk v hv G hP
  exact exists_equiv_of_models hD S S' v hv G fun n =>
    hΘ W W' S S' ht hp hlt ℓ hℓ hodd hk v hv n (G n) (Classical.choice (hP n))

/-- **The downstream seam from level descent and level finiteness.** -/
theorem thetaDescentFiniteness_of_lvl (hG : DGeomGapsAll K) (hD : LevelSectionDescentLvl K)
    (hP : PrincipalFinitenessLvl K) : ThetaDescentFiniteness K := by
  intro W W' _ _ S S' ht hp hlt ℓ hℓ hodd hk
  refine ⟨thetaFamilyOf W S (hG W S ℓ hℓ hodd hk), thetaFamilyOf W' S' (hG W' S' ℓ hℓ hodd hk),
    ?_⟩
  intro v hv hL G
  exact hP W W' S S' ht hp hlt ℓ hℓ hodd hk v hv G fun n =>
    hD W W' S S' ℓ hℓ hodd hk _ _ v hv n (Classical.choice (hL n)) (G n)

/-- **Deligne's bound from `LevelSectionDescentLvl`, `ThetaDichotomyLvl` and
`ThetaAlbaneseLvl`.** -/
theorem deligneBound_of_lvl' (h : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 1 ≤ n →
      letI : Fintype (GaloisField p n) := Fintype.ofFinite _
      LevelSectionDescentLvl (GaloisField p n) ∧ ThetaDichotomyLvl (GaloisField p n) ∧
        ThetaAlbaneseLvl (GaloisField p n)) :
    RamanujanTau.DeligneBound :=
  deligneBound_of_thetaDescent fun p _ n hn => by
    letI : Fintype (GaloisField p n) := Fintype.ofFinite _
    obtain ⟨hL, hΘ, hJ⟩ := h p n hn
    exact thetaDescentFiniteness_of_lvl (K := GaloisField p n)
      (DGeom.dGeomGapsAll_of_bridge DGeom.PicBridge.picClassBridgeAll) hL
      (principalFinitenessLvl_of_thetaJacobianModelLvl (thetaJacobianModelLvl_of_gaps hΘ hJ)
        (Genus2Descent.Rigid.genus2FrobDescent (GaloisField p n)))

end RamanujanWeil.Arith.Deuring.Geom.G7.LevelIface
