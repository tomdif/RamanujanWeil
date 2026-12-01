import RamanujanWeil.Arith.TIface2_Chain

/-!
# TIface3 — `LevelSectionDescentLvl`, proved; Deligne from the two level Θ Props

`levelSectionDescentLvl_proved` is `C19Final.levelSectionDescentTw_proved` with the level data
kept: `q^*L ≅ 𝒪(N·O) ⊠ 𝒪(N·O')` is `(e⁻¹ ∘ q)^*N ≅ Q.q^*N ≅ LD ⊠ LD₁` (`eN`).
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil
  RamanujanWeil.Arith.Deuring.Geom.G6 RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois
  RamanujanWeil.Arith.Deuring.Geom.G7.LevelDescent Stacks.Descent

open scoped Classical

attribute [local instance] constModObj

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K]

set_option maxHeartbeats 30000000 in
/-- **`LevelSectionDescentLvl`, proved** (the proof of `levelSectionDescentTw_proved`, keeping
`q^*L ≅ 𝒪(N·O) ⊠ 𝒪(N·O')`). -/
theorem levelSectionDescentLvl_proved : LevelIface.LevelSectionDescentLvl K := by
  intro W W' _ _ S S' ℓ hℓ _ hk h h' v hv n L G
  haveI := isAbelianVariety_tensor S.J S'.J
  haveI := finite_Γ (E := S.J) (E' := S'.J) ℓ v hℓ hk n
  haveI : Finite (Tor S.J (ℓ ^ (n + 1))) := finite_tor (E := S.J) ℓ hℓ hk n
  have : Stacks.Morphisms.IsFiniteLocallyFree
      (constantGroupSchemeObj (Γ ℓ v n) (Spec (.of (AlgebraicClosure K)))).hom :=
    isFiniteLocallyFree_constantGroupScheme (Γ ℓ v n) (Spec (.of (AlgebraicClosure K)))
  obtain ⟨Q⟩ := nonempty_translationQuotient (constJ (Γ ℓ v n)) (isTranslation_constJ _)
    (hasAffineFinitePointsInFibres_of_isProjective (S.J ⊗ S'.J).hom
      (isProjective_of_isAbelianVariety (AlgebraicClosure K) (S.J ⊗ S'.J)))
  obtain ⟨e, heh, hei, heq⟩ := exists_iso_glue' G Q
  have hN : 2 ≤ ℓ ^ (n + 1) := hℓ.two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero n) ℓ)
  obtain ⟨LD⟩ := nonempty_lineWithDivisor S.J.hom (DJ W S (ℓ ^ (n + 1)))
  obtain ⟨LD₁⟩ := nonempty_lineWithDivisor S'.J.hom (DJ W' S' (ℓ ^ (n + 1)))
  haveI : IsFinite Q.q.left :=
    ((Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
      Q.q.left).mp Q.finiteLocallyFree).1
  haveI : Etale Q.q.left := etale_q Q
  haveI : Surjective Q.q.left := Q.surjective
  obtain ⟨N, ⟨ε⟩⟩ := exists_descent Q.q.left (action Q) (descDatum v n h h' L hN LD LD₁ Q)
  -- the polarization on `Q.B`, as in `principallyPolarized_Q`
  have eN : (Scheme.Modules.pullback Q.q.left).obj N.obj ≅
      externalTensorProduct S.J.hom S'.J.hom LD.L LD₁.L :=
    galoisModuleIso Q.q.left (action Q) ε
  have hinv : Stacks.SheafOfModules.IsInvertible Q.B.left.presheaf Q.B.left.ringCatSheaf.2 N.obj :=
    Stacks.Picard.isInvertible_of_pullback_fpqcCover N.obj N.property (galoisFpqcCover Q.q.left)
      fun _ => Stacks.Picard.isInvertible_of_iso eN.symm
        (isInvertible_externalTensorProduct _ _ _ _ LD.inv LD₁.inv)
  letI := overInst Q.B
  have hamp := isAmple_descended (by omega) LD LD₁ (Γ ℓ v n) Q N.obj hinv eN
  have hfin := finrank_descended v n h h' L hN LD LD₁ Q hℓ hk N ε
  -- move to `G.B` along `e`
  letI : G.B.left.Over (Spec (.of (AlgebraicClosure K))) := ⟨G.B.hom⟩
  have hw : e.inv.left ≫ Q.B.hom = G.B.hom := Over.w e.inv
  haveI : IsIso e.inv.left := (inferInstance : IsIso ((Over.forget _).map e.inv))
  let d : G.B.left ≅ Q.B.left := asIso e.inv.left
  have hq : Q.q.left ≫ e.hom.left = G.q.left := by rw [← Over.comp_left, heq]
  have hie : e.hom.left ≫ e.inv.left = 𝟙 _ := by rw [← Over.comp_left, e.hom_inv_id, Over.id_left]
  have hei : e.inv.left ≫ e.hom.left = 𝟙 _ := by rw [← Over.comp_left, e.inv_hom_id, Over.id_left]
  have hqi : G.q.left ≫ e.inv.left = Q.q.left := by rw [← hq, Category.assoc, hie, Category.comp_id]
  have pullIso : (Scheme.Modules.pullback G.q.left).obj
      ((Scheme.Modules.pullback e.inv.left).obj N.obj) ≅
      externalTensorProduct S.J.hom S'.J.hom LD.L LD₁.L :=
    (Scheme.Modules.pullbackComp G.q.left e.inv.left).app N.obj ≪≫
      (Scheme.Modules.pullbackCongr hqi).app N.obj ≪≫ eN
  refine ⟨⟨(Scheme.Modules.pullback e.inv.left).obj N.obj,
    Stacks.InvertiblePullback.isInvertibleModule_pullback e.inv.left N.obj,
    Stacks.AmpleBridge.isAmple_pullbackModule_of_isIso e.inv.left N.obj hamp, ?_, ?_, LD, LD₁,
    pullIso⟩⟩
  · unfold LevelIface.H0One
    have iso := globalSectionsOverPullbackIso d Q.B.hom G.B.hom hw (F := N.obj)
      (Iso.refl ((Scheme.Modules.pullback e.inv.left).obj N.obj))
    letI := Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule
      (AlgebraicClosure K) Q.B.left N.obj
    rw [← hfin]
    exact (iso.toLinearEquiv.finrank_eq).symm
  intro ψ hψ
  obtain ⟨ψ0, hψ0, hq0⟩ := ThetaJ.exists_isTwist_glue
    (ThetaJ.isTwist_tensor (ThetaJ.isTwist_J S) (ThetaJ.isTwist_J S'))
    (πA_mem_Γ ℓ v hv n) G (G.πB S.π S'.π hv) (G.q_πB hv)
  haveI hFE : Epi (RamanujanWeil.Arith.Deuring.Descent.FX G.B) := FrobCentral.absFrobEpi K G.B
  haveI : Epi (G.πB S.π S'.π hv).left := by
    have : (G.πB S.π S'.π hv).left = RamanujanWeil.Arith.Deuring.Descent.FX G.B ≫ inv ψ.hom := by
      rw [← hψ.π_ψ, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [this]; infer_instance
  have hψeq : ψ.hom = ψ0.hom := by
    rw [← cancel_epi (G.πB S.π S'.π hv).left, hψ.π_ψ, hψ0.π_ψ]
  set ψQ := e.hom.left ≫ ψ.hom ≫ e.inv.left with hψQ
  have w : (ψA S S').hom ≫ Q.q.left = Q.q.left ≫ ψQ := by
    rw [hψQ, reassoc_of% hq, hψeq, reassoc_of% hq0, hqi]
  obtain ⟨y, ⟨i⟩⟩ := twist_iso_translate v n h h' L hN LD LD₁ Q N ε ψQ w
  have iM : (Scheme.Modules.pullback ψQ).obj N.obj ≅
      (Scheme.Modules.pullback (transB v n Q y)).obj N.obj := (ObjectProperty.ι _).mapIso i
  have h1 : ψ.hom ≫ e.inv.left = e.inv.left ≫ ψQ := by
    rw [hψQ, reassoc_of% hei]
  set cQ : Pt Q.B := lift (pt y) (pt (0 : Tor S'.J (ℓ ^ (n + 1)))) ≫ Q.q with hcQ
  refine ⟨cQ ≫ e.hom, ⟨?_⟩⟩
  haveI := hei
  have h2 : (LevelDescent.transl (cQ ≫ e.hom)).left ≫ e.inv.left =
      e.inv.left ≫ transB v n Q y := by
    have hT := translate_comp_hom' e.inv (cQ ≫ e.hom)
    have hc : (cQ ≫ e.hom) ≫ e.inv = cQ := by
      rw [Category.assoc, e.hom_inv_id, Category.comp_id]
    rw [hc] at hT
    rw [ThetaJ.levelTransl_eq_translate]
    exact congrArg (fun m => CommaMorphism.left m) hT
  exact (Scheme.Modules.pullbackComp ψ.hom e.inv.left).app N.obj ≪≫
    (Scheme.Modules.pullbackCongr h1).app N.obj ≪≫
    ((Scheme.Modules.pullbackComp e.inv.left ψQ).app N.obj).symm ≪≫
    (Scheme.Modules.pullback e.inv.left).mapIso iM ≪≫
    (Scheme.Modules.pullbackComp e.inv.left (transB v n Q y)).app N.obj ≪≫
    ((Scheme.Modules.pullbackCongr h2).app N.obj).symm ≪≫
    ((Scheme.Modules.pullbackComp (LevelDescent.transl (cQ ≫ e.hom)).left e.inv.left).app N.obj).symm

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

namespace RamanujanWeil.Arith.Deuring.Geom.G7.LevelIface

/-- **Deligne's bound from `ThetaDichotomyLvl` and `ThetaAlbaneseLvl`** (level descent, Frobenius
stability, D-geom and genus-2 descent are proved). -/
theorem deligneBound_of_lvl (h : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 1 ≤ n →
      letI : Fintype (GaloisField p n) := Fintype.ofFinite _
      ThetaDichotomyLvl (GaloisField p n) ∧ ThetaAlbaneseLvl (GaloisField p n)) :
    RamanujanTau.DeligneBound :=
  deligneBound_of_lvl' fun p _ n hn => by
    letI : Fintype (GaloisField p n) := Fintype.ofFinite _
    exact ⟨DGeom.PicBridge.levelSectionDescentLvl_proved, h p n hn⟩

end RamanujanWeil.Arith.Deuring.Geom.G7.LevelIface

