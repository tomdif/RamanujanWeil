import RamanujanWeil.Arith.B7PullSec
import RamanujanWeil.Arith.B3Main

/-!
# B7 — coordinates on `Γ(J, L)`

`Ψ_J` is a `k̄`-algebra isomorphism carrying `L(N·O)` onto `L(D_J)` (`map_rrSpace_eq_J`), and the
coordinate `genericCoord` identifies `Γ(J, L)` with `L(D_J)` (`range_coordLinear`).
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 Stacks.Zeta

open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]
  (S : Jac.JacSite W₀)

lemma ffAlg_algebraMap_J (c : AlgebraicClosure K) :
    @algebraMap (AlgebraicClosure K) S.J.left.functionField _ _ (ffAlg S.J.hom) c =
      (S.J.left.germToFunctionField ⊤).hom (RamanujanWeil.B6.baseGlobal (AlgebraicClosure K) S.J c) :=
  rfl

/-- `Ψ_J` as a `k̄`-algebra isomorphism. -/
def ΨJA : letI := ffAlg S.J.hom; Kf (Wbar W₀) ≃ₐ[AlgebraicClosure K] S.J.left.functionField :=
  letI := ffAlg S.J.hom
  AlgEquiv.ofRingEquiv (f := ΨJ W₀ S) fun c => (ΨJ_const W₀ S c).trans (ffAlg_algebraMap_J W₀ S c).symm

lemma ΨJA_apply (w : Kf (Wbar W₀)) : letI := ffAlg S.J.hom; ΨJA W₀ S w = ΨJ W₀ S w := rfl

/-- **`Ψ_J(L(N·O)) = L(D_J)`.** -/
theorem map_rrSpace_eq_J {N : ℕ} (hN : 1 ≤ N) :
    letI := ffAlg S.J.hom
    (DGeom.rrSpace (Wbar W₀) N).map (ΨJA W₀ S).toLinearMap =
      Stacks.Zeta.rrSpace S.J.hom (DJ W₀ S N) := by
  letI := ffAlg S.J.hom
  have hE := map_rrSpace_eq W₀ hN
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hv : (letI := ffAlg (Jac.gw W₀); Ψ W₀ w ∈ Stacks.Zeta.rrSpace (Jac.gw W₀) (DO W₀ N)) := by
      rw [← hE]; exact ⟨w, hw, rfl⟩
    have := (mem_rrSpace_pullDiv₂_iff (g := S.J.hom) (g' := Jac.gw W₀) (ιJ W₀ S) (DO W₀ N)
      (Ψ W₀ w)).1 hv
    exact this
  · intro hu
    obtain ⟨w, rfl⟩ : ∃ w, ΨJ W₀ S w = u := ⟨(ΨJ W₀ S).symm u, (ΨJ W₀ S).apply_symm_apply u⟩
    have hv := (mem_rrSpace_pullDiv₂_iff (g := S.J.hom) (g' := Jac.gw W₀) (ιJ W₀ S) (DO W₀ N)
      (Ψ W₀ w)).2 hu
    rw [← hE] at hv
    obtain ⟨w', hw', he⟩ := hv
    have : w' = w := (Ψ W₀).injective he
    subst this
    exact ⟨w', hw', rfl⟩

variable {N : ℕ} (hN : 1 ≤ N) (LD : LineWithDivisor S.J.hom (DJ W₀ S N))

/-- The `k̄`-module of global sections used by the coordinate. -/
abbrev SecJ : ModuleCat (AlgebraicClosure K) :=
  (ModuleCat.restrictScalars (globalAlgebraMap S.J.hom)).obj
    ((_root_.SheafOfModules.evaluation S.J.left.ringCatSheaf (Opposite.op (⊤ : S.J.left.Opens))).obj
      LD.L)

include hN in
lemma range_coord_eq :
    letI := ffAlg S.J.hom
    LinearMap.range (coordLinear S.J.hom LD.L LD.s LD.hs) =
      (DGeom.rrSpace (Wbar W₀) N).map (ΨJA W₀ S).toLinearMap := by
  letI := ffAlg S.J.hom
  rw [range_coordLinear, LD.div, map_rrSpace_eq_J W₀ S hN]

/-- **Coordinates `Γ(J, L) ≃ L(N·O)`.** -/
def coordRR : SecJ W₀ S LD ≃ₗ[AlgebraicClosure K] DGeom.rrSpace (Wbar W₀) N :=
  letI := ffAlg S.J.hom
  (LinearEquiv.ofInjective _ (coordLinear_injective S.J.hom LD.L LD.s LD.hs)).trans
    ((LinearEquiv.ofEq _ _ (range_coord_eq W₀ S hN LD)).trans
      ((ΨJA W₀ S).toLinearEquiv.submoduleMap (DGeom.rrSpace (Wbar W₀) N)).symm)

lemma ΨJ_coordRR (t : SecJ W₀ S LD) :
    ΨJ W₀ S ((coordRR W₀ S hN LD t : DGeom.rrSpace (Wbar W₀) N) : Kf (Wbar W₀)) =
      genericCoord S.J.left LD.L LD.s LD.hs t := by
  letI := ffAlg S.J.hom
  have := ((ΨJA W₀ S).toLinearEquiv.submoduleMap (DGeom.rrSpace (Wbar W₀) N)).apply_symm_apply
    (LinearEquiv.ofEq _ _ (range_coord_eq W₀ S hN LD)
      (LinearEquiv.ofInjective _ (coordLinear_injective S.J.hom LD.L LD.s LD.hs) t))
  exact congrArg Subtype.val this

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

