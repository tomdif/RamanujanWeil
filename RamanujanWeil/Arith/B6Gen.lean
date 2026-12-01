import RamanujanWeil.Arith.B6CurveScale

/-!
# B6 — curve theta isomorphisms along an arbitrary translation map

The curve lemmas restated for any open immersion `τ : J ⟶ J` (in practice a translation
`(translate z).hom.left`) together with an equation `tJ (aj P) = τ`, so that the descent datum
can be indexed by points of `J` without dependent rewriting.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  Stacks.Zeta Stacks.AlgebraicGeometry.ReflexiveModules RamanujanWeil.Arith.Deuring.Geom.G6

open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]
  (S : Jac.JacSite W₀)

/-- Theta isomorphisms along any map equal to `t_{aj P}`. -/
theorem exists_thetaIso_of_eq (hAJ : AbelJacobiMathlib W₀ S) {N : ℕ} (hN : 2 ≤ N)
    {θ : Amb (Wbar W₀)} (hθ : θ ∈ thetaGroup (Wbar W₀) (DGeom.rrSpace (Wbar W₀) N))
    (LD : LineWithDivisor S.J.hom (DJ W₀ S N)) (τ : S.J.left ⟶ S.J.left) [IsOpenImmersion τ]
    [IsDominant τ] (hτ : tJ W₀ S (ajEquiv W₀ S θ.right.toAdd) = τ) :
    ∃ Φ : LD.L.restrict τ ≅ LD.L,
      stalkMapOfHom Φ.hom (genericPoint S.J.left)
          ((genericStalkRestrictAddEquiv τ LD.L).symm (genericValue S.J.left LD.L LD.s)) =
        ΨJ W₀ S (θ.left : Kf (Wbar W₀)) • genericValue S.J.left LD.L LD.s := by
  subst hτ
  obtain ⟨Φ, h, -⟩ := exists_thetaIso_J W₀ S hAJ hN hθ LD
  exact ⟨Φ, h⟩

/-- Translation coordinates along any map equal to `t_{aj P}`. -/
theorem ffe_ΨJ_of_eq (hAJ : AbelJacobiMathlib W₀ S) (P : ((Wbar W₀)⁄(AlgebraicClosure K)).Point)
    (τ : S.J.left ⟶ S.J.left) [IsOpenImmersion τ] [IsDominant τ]
    (hτ : tJ W₀ S (ajEquiv W₀ S P) = τ) (w : Kf (Wbar W₀)) :
    Stacks.Chow.functionFieldEquiv_openImmersion τ (ΨJ W₀ S w) = ΨJ W₀ S (trans (Wbar W₀) P w) := by
  subst hτ
  exact tJ_ΨJ W₀ S hAJ w

set_option maxHeartbeats 400000 in
/-- **The curve cocycle along arbitrary maps.** -/
theorem curve_compose_gen {N : ℕ} (LD : LineWithDivisor S.J.hom (DJ W₀ S N))
    (τ₁ τ₂ τ₃ : S.J.left ⟶ S.J.left) [IsOpenImmersion τ₁] [IsDominant τ₁] [IsOpenImmersion τ₂]
    [IsDominant τ₂] [IsOpenImmersion τ₃] [IsDominant τ₃] (h : τ₁ ≫ τ₂ = τ₃)
    (Φ₁ : LD.L.restrict τ₁ ⟶ LD.L) (Φ₂ : LD.L.restrict τ₂ ⟶ LD.L) (Φ₃ : LD.L.restrict τ₃ ⟶ LD.L)
    (f₁ f₂ f₃ : S.J.left.functionField)
    (h₁ : stalkMapOfHom Φ₁ (genericPoint S.J.left)
      ((genericStalkRestrictAddEquiv τ₁ LD.L).symm (genericValue S.J.left LD.L LD.s)) =
      f₁ • genericValue S.J.left LD.L LD.s)
    (h₂ : stalkMapOfHom Φ₂ (genericPoint S.J.left)
      ((genericStalkRestrictAddEquiv τ₂ LD.L).symm (genericValue S.J.left LD.L LD.s)) =
      f₂ • genericValue S.J.left LD.L LD.s)
    (h₃ : stalkMapOfHom Φ₃ (genericPoint S.J.left)
      ((genericStalkRestrictAddEquiv τ₃ LD.L).symm (genericValue S.J.left LD.L LD.s)) =
      f₃ • genericValue S.J.left LD.L LD.s)
    (hf : f₃ = Stacks.Chow.functionFieldEquiv_openImmersion τ₁ f₂ * f₁) :
    Scheme.Modules.restrictCompose τ₁ τ₂ LD.L Φ₁ Φ₂ =
      (Scheme.Modules.restrictFunctorCongr h).hom.app LD.L ≫ Φ₃ := by
  subst h
  apply hom_ext_of_genericStalk S.J.left
  intro m
  obtain ⟨a, ha⟩ : ∃ a, (genericStalkRestrictAddEquiv (τ₁ ≫ τ₂) LD.L) m =
      a • genericValue S.J.left LD.L LD.s :=
    ⟨(genericBasisEquiv S.J.left LD.L LD.s LD.hs).symm
      ((genericStalkRestrictAddEquiv (τ₁ ≫ τ₂) LD.L) m), by
      rw [← genericBasisEquiv_apply S.J.left LD.L LD.s LD.hs, LinearEquiv.apply_symm_apply]⟩
  have hm : m = Stacks.Chow.functionFieldEquiv_openImmersion (τ₁ ≫ τ₂) a •
      (genericStalkRestrictAddEquiv (τ₁ ≫ τ₂) LD.L).symm (genericValue S.J.left LD.L LD.s) := by
    rw [← E_symm_smul, ← ha, AddEquiv.symm_apply_apply]
  have hc : stalkMapOfHom ((Scheme.Modules.restrictFunctorCongr (rfl : τ₁ ≫ τ₂ = τ₁ ≫ τ₂)).hom.app LD.L)
      (genericPoint S.J.left) ((genericStalkRestrictAddEquiv (τ₁ ≫ τ₂) LD.L).symm
        (genericValue S.J.left LD.L LD.s)) =
      (genericStalkRestrictAddEquiv (τ₁ ≫ τ₂) LD.L).symm (genericValue S.J.left LD.L LD.s) := by
    apply (genericStalkRestrictAddEquiv (τ₁ ≫ τ₂) LD.L).injective
    rw [E_congr, AddEquiv.apply_symm_apply]
  rw [hm, Stacks.AlgebraicGeometry.ReflexiveEquivalence.stalkMapOfHom_smul,
    Stacks.AlgebraicGeometry.ReflexiveEquivalence.stalkMapOfHom_smul,
    stalk_restrictCompose τ₁ τ₂ LD.L Φ₁ Φ₂ (genericValue S.J.left LD.L LD.s) _ _ h₁ h₂,
    stalkMapOfHom_comp_apply, hc, h₃, hf]

set_option maxHeartbeats 400000 in
/-- **Central scalars along arbitrary maps.** -/
theorem curve_scale_gen {N : ℕ} (LD : LineWithDivisor S.J.hom (DJ W₀ S N))
    (τ : S.J.left ⟶ S.J.left) [IsOpenImmersion τ] [IsDominant τ] (f : Kf (Wbar W₀))
    (c : AlgebraicClosure K) (Φ Φ' : LD.L.restrict τ ⟶ LD.L)
    (h : stalkMapOfHom Φ (genericPoint S.J.left)
      ((genericStalkRestrictAddEquiv τ LD.L).symm (genericValue S.J.left LD.L LD.s)) =
      ΨJ W₀ S f • genericValue S.J.left LD.L LD.s)
    (h' : stalkMapOfHom Φ' (genericPoint S.J.left)
      ((genericStalkRestrictAddEquiv τ LD.L).symm (genericValue S.J.left LD.L LD.s)) =
      ΨJ W₀ S (f * algebraMap (AlgebraicClosure K) (Kf (Wbar W₀)) c) •
        genericValue S.J.left LD.L LD.s) :
    letI := AlgebraicGeometry.modulesLinear (AlgebraicClosure K) S.J
    Φ' = c • Φ := by
  letI := AlgebraicGeometry.modulesLinear (AlgebraicClosure K) S.J
  apply hom_ext_of_genericStalk S.J.left
  intro m
  obtain ⟨a, ha⟩ : ∃ a, (genericStalkRestrictAddEquiv τ LD.L) m =
      a • genericValue S.J.left LD.L LD.s :=
    ⟨(genericBasisEquiv S.J.left LD.L LD.s LD.hs).symm ((genericStalkRestrictAddEquiv τ LD.L) m), by
      rw [← genericBasisEquiv_apply S.J.left LD.L LD.s LD.hs, LinearEquiv.apply_symm_apply]⟩
  have hm : m = Stacks.Chow.functionFieldEquiv_openImmersion τ a •
      (genericStalkRestrictAddEquiv τ LD.L).symm (genericValue S.J.left LD.L LD.s) := by
    rw [← E_symm_smul, ← ha, AddEquiv.symm_apply_apply]
  rw [stalkMapOfHom_baseSmul (AlgebraicClosure K) S.J c Φ, hm,
    Stacks.AlgebraicGeometry.ReflexiveEquivalence.stalkMapOfHom_smul,
    Stacks.AlgebraicGeometry.ReflexiveEquivalence.stalkMapOfHom_smul, h, h', map_mul,
    ΨJ_const, smul_smul, smul_smul, smul_smul, mul_comm (ΨJ W₀ S f), ← mul_assoc,
    mul_comm _ (S.J.left.presheaf.germ _ _ _ _)]

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

