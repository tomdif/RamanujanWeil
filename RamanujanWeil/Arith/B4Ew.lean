import RamanujanWeil.Arith.B4Iso
import RamanujanWeil.Arith.B3Main
import RamanujanWeil.Arith.TransB2All

/-!
# Theta isomorphisms on `E_W` from the algebraic theta group (bridge B4, part 9)

For `θ = (f, P)` in the algebraic theta group of `L_alg(N·O)` (`N ≥ 2`, `P ≠ 0`), the geometric
translation `τ_P` and `Ψ f` satisfy `D ∘ τ_P = D + div(Ψ f)` for `D = N·O` (`pullDiv_thetaGroup`),
so the theta isomorphism `L|_{τ_P} ≅ L` exists, acting on sections as `Ψ ∘ thetaAct θ ∘ Ψ⁻¹`
(`exists_thetaIso_Ew`).
-/

universe u

open AlgebraicGeometry CategoryTheory WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 Stacks.Zeta
open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]

lemma deg_DO (N : ℕ) : deg (DO W₀ N) = N := by
  simp [deg, DO, Finsupp.sum_single_index]

/-- `thetaAct θ` is injective. -/
lemma thetaAct_injective (θ : Amb (Wbar W₀)) : Function.Injective (thetaAct (Wbar W₀) θ) := by
  intro a b h
  rw [thetaAct_apply, thetaAct_apply] at h
  exact (trans (Wbar W₀) θ.right.toAdd).injective (mul_left_cancel₀ θ.left.ne_zero h)

/-- **Theta divisors on `E_W`.** -/
theorem pullDiv_thetaGroup (S : Jac.JacSite W₀) (hAJ : AbelJacobiMathlib W₀ S) {N : ℕ}
    (hN : 2 ≤ N) {θ : Amb (Wbar W₀)} (hθ : θ ∈ thetaGroup (Wbar W₀) (DGeom.rrSpace (Wbar W₀) N))
    (hf : Ψ W₀ (θ.left : Kf (Wbar W₀)) ≠ 0) :
    pullDiv (C := Jac.Ew W₀) ((transE W₀ S θ.right.toAdd).left : Jac.Ew W₀ ⟶ Jac.Ew W₀) (DO W₀ N) =
      DO W₀ N + divOf (Jac.gw W₀) hf := by
  letI := ffAlg (Jac.gw W₀)
  refine pullDiv_eq_of_preserves (Jac.gw W₀) _ (genus_gw W₀) (by rw [deg_DO]; exact_mod_cast hN)
    hf fun u => ?_
  obtain ⟨v, rfl⟩ : ∃ v, Ψ W₀ v = u := ⟨(Ψ W₀).symm u, (Ψ W₀).apply_symm_apply u⟩
  have hB3 := map_rrSpace_eq W₀ (N := N) (by omega)
  have hmem : ∀ w, Ψ W₀ w ∈ Stacks.Zeta.rrSpace (Jac.gw W₀) (DO W₀ N) ↔
      w ∈ DGeom.rrSpace (Wbar W₀) N := by
    intro w
    rw [← hB3, Submodule.mem_map]
    constructor
    · rintro ⟨w', hw', he⟩
      rwa [(Ψ W₀).injective he] at hw'
    · intro hw
      exact ⟨w, hw, rfl⟩
  have hB2 : Ψ W₀ (θ.left : Kf (Wbar W₀)) *
      dominantFunctionFieldMap (X := Jac.Ew W₀) (S := Jac.Ew W₀) ((transE W₀ S θ.right.toAdd).left : Jac.Ew W₀ ⟶ Jac.Ew W₀)
        (Ψ W₀ v) = Ψ W₀ (thetaAct (Wbar W₀) θ v) := by
    have h : dominantFunctionFieldMap (X := Jac.Ew W₀) (S := Jac.Ew W₀)
        ((transE W₀ S θ.right.toAdd).left : Jac.Ew W₀ ⟶ Jac.Ew W₀) (Ψ W₀ v) =
        Ψ W₀ (trans (Wbar W₀) θ.right.toAdd v) := pullback_transE_all W₀ S hAJ θ.right.toAdd v
    rw [thetaAct_apply, map_mul, h]
  rw [hB2, hmem, hmem]
  have hθ' : (DGeom.rrSpace (Wbar W₀) N).map (thetaAct (Wbar W₀) θ) =
      DGeom.rrSpace (Wbar W₀) N := hθ
  constructor
  · intro hv
    rw [← hθ']
    exact ⟨v, hv, rfl⟩
  · intro hv
    rw [← hθ'] at hv
    obtain ⟨w, hw, he⟩ := hv
    rwa [← thetaAct_injective W₀ θ he]

/-- **Bridge B4 on `E_W`**: the geometric theta isomorphism of `θ = (f, P)` (`P ≠ 0`) acts on
coordinates of global sections as the algebraic `thetaAct θ`, through `Ψ`. -/
theorem exists_thetaIso_Ew (S : Jac.JacSite W₀) (hAJ : AbelJacobiMathlib W₀ S) {N : ℕ}
    (hN : 2 ≤ N) {θ : Amb (Wbar W₀)} (hθ : θ ∈ thetaGroup (Wbar W₀) (DGeom.rrSpace (Wbar W₀) N))
    (LD : LineWithDivisor (Jac.gw W₀) (DO W₀ N)) :
    ∃ Φ : LD.L.restrict ((transE W₀ S θ.right.toAdd).left : Jac.Ew W₀ ⟶ Jac.Ew W₀) ≅ LD.L,
      ∀ t : Γ(LD.L, ⊤),
        genericCoord (Jac.Ew W₀) LD.L LD.s LD.hs (Scheme.Modules.Hom.app Φ.hom ⊤
            (show Γ(LD.L.restrict ((transE W₀ S θ.right.toAdd).left : Jac.Ew W₀ ⟶ Jac.Ew W₀), ⊤)
              from LD.L.presheaf.map (homOfLE (le_top : ((transE W₀ S θ.right.toAdd).left :
                Jac.Ew W₀ ⟶ Jac.Ew W₀) ''ᵁ (⊤ : (Jac.Ew W₀).Opens) ≤ ⊤)).op t)) =
          Ψ W₀ (thetaAct (Wbar W₀) θ
            ((Ψ W₀).symm (genericCoord (Jac.Ew W₀) LD.L LD.s LD.hs t))) := by
  have hf : Ψ W₀ (θ.left : Kf (Wbar W₀)) ≠ 0 :=
    (map_ne_zero_iff _ (Ψ W₀).injective).2 θ.left.ne_zero
  obtain ⟨Φ, -, hΦ⟩ := exists_thetaIso (Jac.gw W₀)
    ((transE W₀ S θ.right.toAdd).left : Jac.Ew W₀ ⟶ Jac.Ew W₀) LD hf
    (pullDiv_thetaGroup W₀ S hAJ hN hθ hf)
  refine ⟨Φ, fun t => ?_⟩
  rw [hΦ t]
  set ρ := genericCoord (Jac.Ew W₀) LD.L LD.s LD.hs t
  have h : dominantFunctionFieldMap (X := Jac.Ew W₀) (S := Jac.Ew W₀)
      ((transE W₀ S θ.right.toAdd).left : Jac.Ew W₀ ⟶ Jac.Ew W₀) (Ψ W₀ ((Ψ W₀).symm ρ)) =
      Ψ W₀ (trans (Wbar W₀) θ.right.toAdd ((Ψ W₀).symm ρ)) :=
    pullback_transE_all W₀ S hAJ θ.right.toAdd _
  rw [RingEquiv.apply_symm_apply] at h
  rw [thetaAct_apply, map_mul, ← h]
  rfl

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

#print axioms RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge.exists_thetaIso_Ew
