import RamanujanWeil.Arith.B8J

/-!
# Theta isomorphisms on `J_W` (bridge B8, part 3)

With `Ψ_J = ι^♯ ∘ Ψ : k̄(W) ≃ k̄(J_W)` and `D_J = (N·O) ∘ ι`, every `θ = (f, P)` in the algebraic
theta group (`P ≠ 0`) gives `D_J ∘ t_{aj P} = D_J + div(Ψ_J f)` (`pullDiv_tJ`) and an isomorphism
`L|_{t_{aj P}} ≅ L` acting on coordinates as `Ψ_J ∘ thetaAct θ ∘ Ψ_J⁻¹` (`exists_thetaIso_J`).
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory WeierstrassCurve WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 Stacks.Zeta
  Stacks.AlgebraicGeometry.ReflexiveModules
  RamanujanWeil.Arith.Deuring.Geom.G6
open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]
  (S : Jac.JacSite W₀)

/-- `Ψ_J : k̄(W) ≃ k̄(J_W)`. -/
def ΨJ : Kf (Wbar W₀) ≃+* S.J.left.functionField :=
  (Ψ W₀).trans (Stacks.Chow.functionFieldEquiv_openImmersion (ιJ W₀ S))

lemma ΨJ_apply (w : Kf (Wbar W₀)) :
    ΨJ W₀ S w = dominantFunctionFieldMap (ιJ W₀ S) (Ψ W₀ w) := rfl

/-- `D_J = (N·O) ∘ ι`. -/
def DJ (N : ℕ) : ClosedPoint S.J.left →₀ ℤ := pullDiv₂ (ιJ W₀ S) (DO W₀ N)

instance isIso_tJ (x : 𝟙_ (Over (Spec (.of (AlgebraicClosure K)))) ⟶ S.J) : IsIso (tJ W₀ S x) :=
  (inferInstance : IsIso ((Over.forget _).map (G6.translate x).hom))

lemma pullDiv_eq_pullDiv₂ {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] (τ : C ⟶ C)
    [IsIso τ] (D : ClosedPoint C →₀ ℤ) : pullDiv τ D = pullDiv₂ τ D := rfl

lemma pullDiv₂_add {C C' : Scheme.{u}} [IsIntegral C] [IsIntegral C'] [IsLocallyNoetherian C]
    [IsLocallyNoetherian C'] (κ : C ⟶ C') [IsIso κ] (D D' : ClosedPoint C' →₀ ℤ) :
    pullDiv₂ κ (D + D') = pullDiv₂ κ D + pullDiv₂ κ D' := by
  ext x; simp

lemma pullDiv₂_congr {C C' : Scheme.{u}} [IsIntegral C] [IsIntegral C'] [IsLocallyNoetherian C]
    [IsLocallyNoetherian C'] {a b : C ⟶ C'} [IsIso a] [IsIso b] (h : a = b)
    (D : ClosedPoint C' →₀ ℤ) : pullDiv₂ a D = pullDiv₂ b D := by
  subst h; rfl

lemma dffm_congr {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] {a b : X ⟶ Y} [IsDominant a]
    [IsDominant b] (h : a = b) : dominantFunctionFieldMap a = dominantFunctionFieldMap b := by
  subst h; rfl

/-- **Theta divisors on `J_W`.** -/
theorem pullDiv_tJ (hAJ : AbelJacobiMathlib W₀ S) {N : ℕ} (hN : 2 ≤ N) {θ : Amb (Wbar W₀)}
    (hθ : θ ∈ thetaGroup (Wbar W₀) (DGeom.rrSpace (Wbar W₀) N))
    (hfJ : ΨJ W₀ S (θ.left : Kf (Wbar W₀)) ≠ 0) :
    pullDiv (tJ W₀ S (ajEquiv W₀ S θ.right.toAdd)) (DJ W₀ S N) =
      DJ W₀ S N + divOf S.J.hom hfJ := by
  have hf : Ψ W₀ (θ.left : Kf (Wbar W₀)) ≠ 0 :=
    (map_ne_zero_iff _ (Ψ W₀).injective).2 θ.left.ne_zero
  have hE := pullDiv_thetaGroup W₀ S hAJ hN hθ hf
  rw [pullDiv_eq_pullDiv₂] at hE
  rw [pullDiv_eq_pullDiv₂, DJ, ← pullDiv₂_comp, pullDiv₂_congr (tJ_comp_ι W₀ S θ.right.toAdd),
    pullDiv₂_comp, hE, pullDiv₂_add]
  congr 1
  ext x
  simp only [pullDiv₂_apply, divOf_apply, ΨJ_apply]
  rw [ord_dffm₂]
  rfl

/-- **Bridge B4 on `J_W`**: the theta isomorphism of `θ = (f, P)` (`P ≠ 0`) on `J_W` acts on
coordinates of global sections as `Ψ_J ∘ thetaAct θ ∘ Ψ_J⁻¹`. -/
theorem exists_thetaIso_J (hAJ : AbelJacobiMathlib W₀ S) {N : ℕ} (hN : 2 ≤ N)
    {θ : Amb (Wbar W₀)} (hθ : θ ∈ thetaGroup (Wbar W₀) (DGeom.rrSpace (Wbar W₀) N))
    (LD : LineWithDivisor S.J.hom (DJ W₀ S N)) :
    ∃ Φ : LD.L.restrict (tJ W₀ S (ajEquiv W₀ S θ.right.toAdd)) ≅ LD.L,
      stalkMapOfHom Φ.hom (genericPoint S.J.left)
          ((genericStalkRestrictAddEquiv (tJ W₀ S (ajEquiv W₀ S θ.right.toAdd)) LD.L).symm
            (genericValue S.J.left LD.L LD.s)) =
        ΨJ W₀ S (θ.left : Kf (Wbar W₀)) • genericValue S.J.left LD.L LD.s ∧
      ∀ t : Γ(LD.L, ⊤),
        genericCoord S.J.left LD.L LD.s LD.hs (Scheme.Modules.Hom.app Φ.hom ⊤
            (show Γ(LD.L.restrict (tJ W₀ S (ajEquiv W₀ S θ.right.toAdd)), ⊤) from
              LD.L.presheaf.map (homOfLE (le_top : (tJ W₀ S (ajEquiv W₀ S θ.right.toAdd)) ''ᵁ
                (⊤ : S.J.left.Opens) ≤ ⊤)).op t)) =
          ΨJ W₀ S (thetaAct (Wbar W₀) θ
            ((ΨJ W₀ S).symm (genericCoord S.J.left LD.L LD.s LD.hs t))) := by
  have hfJ : ΨJ W₀ S (θ.left : Kf (Wbar W₀)) ≠ 0 :=
    (map_ne_zero_iff _ (ΨJ W₀ S).injective).2 θ.left.ne_zero
  obtain ⟨Φ, hst, hΦ⟩ := exists_thetaIso S.J.hom (tJ W₀ S (ajEquiv W₀ S θ.right.toAdd)) LD hfJ
    (pullDiv_tJ W₀ S hAJ hN hθ hfJ)
  refine ⟨Φ, ?_, fun t => ?_⟩
  · rw [← meromorphicGenericValue_restrictMeromorphicSection]
    exact hst
  rw [hΦ t]
  set ρ := genericCoord S.J.left LD.L LD.s LD.hs t
  obtain ⟨w, hw⟩ : ∃ w, ΨJ W₀ S w = ρ := ⟨(ΨJ W₀ S).symm ρ, (ΨJ W₀ S).apply_symm_apply ρ⟩
  rw [← hw, RingEquiv.symm_apply_apply, thetaAct_apply, map_mul]
  congr 1
  -- `t^♯ (ι^♯ (Ψ w)) = ι^♯ (τ^♯ (Ψ w)) = ι^♯ (Ψ (trans w))`
  have hB2 : dominantFunctionFieldMap (X := Jac.Ew W₀) (S := Jac.Ew W₀)
      ((transE W₀ S θ.right.toAdd).left : Jac.Ew W₀ ⟶ Jac.Ew W₀) (Ψ W₀ w) =
      Ψ W₀ (trans (Wbar W₀) θ.right.toAdd w) := pullback_transE_all W₀ S hAJ θ.right.toAdd w
  have hc : dominantFunctionFieldMap (tJ W₀ S (ajEquiv W₀ S θ.right.toAdd))
        (dominantFunctionFieldMap (ιJ W₀ S) (Ψ W₀ w)) =
      dominantFunctionFieldMap (ιJ W₀ S) (dominantFunctionFieldMap (X := Jac.Ew W₀) (S := Jac.Ew W₀)
        ((transE W₀ S θ.right.toAdd).left : Jac.Ew W₀ ⟶ Jac.Ew W₀) (Ψ W₀ w)) := by
    rw [← RingHom.comp_apply, ← Stacks.Chow.dominantFunctionFieldMap_comp, ← RingHom.comp_apply,
      ← Stacks.Chow.dominantFunctionFieldMap_comp, dffm_congr (tJ_comp_ι W₀ S θ.right.toAdd)]
  change dominantFunctionFieldMap (tJ W₀ S (ajEquiv W₀ S θ.right.toAdd))
      (dominantFunctionFieldMap (ιJ W₀ S) (Ψ W₀ w)) =
    dominantFunctionFieldMap (ιJ W₀ S) (Ψ W₀ (trans (Wbar W₀) θ.right.toAdd w))
  rw [hc, hB2]

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

#print axioms RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge.exists_thetaIso_J
