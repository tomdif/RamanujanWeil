import RamanujanWeil.Arith.B6Curve
import RamanujanWeil.Arith.B6Const

/-!
# B6 — central scalars on the curve theta isomorphisms

If two theta isomorphisms `L|_{τ} ⟶ L` on `J_W` have generic multipliers `Ψ_J f` and
`Ψ_J (f · c)` for a constant `c ∈ k̄`, the second is `c •` the first, for the `k̄`-linear
structure of modules on `J_W` over `Spec k̄`.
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

set_option maxHeartbeats 400000 in
/-- **Central scalars on the curve.** -/
theorem curve_scale_J {N : ℕ} (LD : LineWithDivisor S.J.hom (DJ W₀ S N))
    (P : ((Wbar W₀)⁄(AlgebraicClosure K)).Point) (f : Kf (Wbar W₀)) (c : AlgebraicClosure K)
    (Φ Φ' : LD.L.restrict (tJ W₀ S (ajEquiv W₀ S P)) ⟶ LD.L)
    (h : stalkMapOfHom Φ (genericPoint S.J.left)
      ((genericStalkRestrictAddEquiv (tJ W₀ S (ajEquiv W₀ S P)) LD.L).symm
        (genericValue S.J.left LD.L LD.s)) =
      ΨJ W₀ S f • genericValue S.J.left LD.L LD.s)
    (h' : stalkMapOfHom Φ' (genericPoint S.J.left)
      ((genericStalkRestrictAddEquiv (tJ W₀ S (ajEquiv W₀ S P)) LD.L).symm
        (genericValue S.J.left LD.L LD.s)) =
      ΨJ W₀ S (f * algebraMap (AlgebraicClosure K) (Kf (Wbar W₀)) c) •
        genericValue S.J.left LD.L LD.s) :
    letI := AlgebraicGeometry.modulesLinear (AlgebraicClosure K) S.J
    Φ' = c • Φ := by
  letI := AlgebraicGeometry.modulesLinear (AlgebraicClosure K) S.J
  apply hom_ext_of_genericStalk S.J.left
  intro m
  obtain ⟨a, ha⟩ : ∃ a, (genericStalkRestrictAddEquiv (tJ W₀ S (ajEquiv W₀ S P)) LD.L) m =
      a • genericValue S.J.left LD.L LD.s :=
    ⟨(genericBasisEquiv S.J.left LD.L LD.s LD.hs).symm
      ((genericStalkRestrictAddEquiv (tJ W₀ S (ajEquiv W₀ S P)) LD.L) m), by
      rw [← genericBasisEquiv_apply S.J.left LD.L LD.s LD.hs, LinearEquiv.apply_symm_apply]⟩
  have hm : m = Stacks.Chow.functionFieldEquiv_openImmersion (tJ W₀ S (ajEquiv W₀ S P)) a •
      (genericStalkRestrictAddEquiv (tJ W₀ S (ajEquiv W₀ S P)) LD.L).symm
        (genericValue S.J.left LD.L LD.s) := by
    rw [← E_symm_smul, ← ha, AddEquiv.symm_apply_apply]
  rw [stalkMapOfHom_baseSmul (AlgebraicClosure K) S.J c Φ, hm,
    Stacks.AlgebraicGeometry.ReflexiveEquivalence.stalkMapOfHom_smul,
    Stacks.AlgebraicGeometry.ReflexiveEquivalence.stalkMapOfHom_smul, h, h', map_mul,
    ΨJ_const, smul_smul, smul_smul, smul_smul, mul_comm (ΨJ W₀ S f), ← mul_assoc, mul_comm _ (S.J.left.presheaf.germ _ _ _ _)]

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

