import RamanujanWeil.Arith.TAlbR3_A9b
import RamanujanWeil.Arith.TAlbR4_DiffDeg
import RamanujanWeil.Arith.C7H0

/-!
# TAlbR4 / A9 (final) — adjunction: `deg(ι^*L₀) = 2` for a genus-2 theta curve

`TAlbR3_A9b.ThetaCurveGeom.invertibleCurveDegree_pullback_eq_two_of_canonicalDegree` proves
`deg(ι^*L₀) = 2` from `deg Ω_{X/K̄} = 2g − 2`. That hypothesis is Stacks 0C1A, vendored in
`TAlbR4_DiffDeg` (`DiffDeg.invertibleCurveDegree_relativeDifferentials_eq_two_mul_genus_sub_two`);
its side condition `H⁰(X, 𝒪_X) = K̄` holds since `X` is integral and proper over the
algebraically closed `K̄` (`C7.isIso_ΓSpecIso_inv_appTop`), and the genus is `2`
(`ThetaCurveGeom.genus_eq`). The two invertibility instances of A9b are discharged too:
`ι^*L₀` is the pullback of an invertible module, and `Ω_{X/K̄}` is invertible on a smooth curve.
-/

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

namespace RamanujanWeil.Arith.TAlbR4

open RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

variable {K : Type u} [Field K] [Fintype K]

/-- **A9: adjunction for a genus-2 theta curve.** Let `ι : X ↪ B` be a theta curve of genus `2`
in an abelian variety `B` over `K̄`, cut out (via `j`) as the zero scheme of a nonzero section `s₀`
of an invertible module `L₀`. Then `deg(ι^*L₀) = 2`. No degree hypothesis: `deg Ω_{X/K̄} = 2g − 2`
is Stacks 0C1A (vendored) and `g = 2`. -/
theorem ThetaCurveGeom.invertibleCurveDegree_pullback_eq_two
    {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) B] (T : ThetaCurveGeom B)
    (L₀ : B.left.Modules) (hL₀ : Stacks.Ample.IsInvertibleModule B.left L₀) (s₀ : Γ(L₀, ⊤))
    (hs₀ : s₀ ≠ 0) (j : T.X ≅ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subscheme)
    (hj : T.incl = j.hom ≫ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subschemeι)
    (hdim : topologicalKrullDim T.X ≤ 1) :
    haveI := T.proper
    invertibleCurveDegree (AlgebraicClosure K) (T.incl ≫ B.hom) hdim
        ((Scheme.Modules.pullback T.incl).obj L₀) = 2 := by
  have := T.proper
  have := T.isCurve
  have := T.smooth
  have : AlgebraicGeometry.IsIntegral T.X :=
    T.isCurve.toIsVariety.toIsIntegral
  have : IsIso ((Scheme.ΓSpecIso (.of (AlgebraicClosure K))).inv ≫ (T.incl ≫ B.hom).appTop) :=
    RamanujanWeil.C7.isIso_ΓSpecIso_inv_appTop (AlgebraicClosure K) (T.incl ≫ B.hom)
  have : AlgebraicGeometry.SheafOfModules.IsInvertible B.left.presheaf
      B.left.ringCatSheaf.2 L₀ := hL₀
  have := RamanujanWeil.Arith.TAlbR3.isInvertible_pullback T.incl L₀
  have := RamanujanWeil.Arith.TAlbR3.isInvertible_relativeDifferentials (AlgebraicClosure K)
    (T.incl ≫ B.hom)
  exact RamanujanWeil.Arith.TAlbR3.ThetaCurveGeom.invertibleCurveDegree_pullback_eq_two_of_canonicalDegree
    T L₀ hL₀ s₀ hs₀ j hj hdim
    (RamanujanWeil.Arith.TAlbR4.DiffDeg.invertibleCurveDegree_relativeDifferentials_eq_two_mul_genus_sub_two
      (T.incl ≫ B.hom))

end RamanujanWeil.Arith.TAlbR4
