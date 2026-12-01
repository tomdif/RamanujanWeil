import RamanujanWeil.Arith.TAlbR9_A15
import RamanujanWeil.Arith.TAlbR8_A17
import RamanujanWeil.Arith.TAlbR6_A12
import RamanujanWeil.Arith.TFix1_Comm
import RamanujanWeil.Arith.TAlbR2_A16
import RamanujanWeil.Arith.TAlb0_A18
import RamanujanWeil.Arith.TIface2_Chain
import RamanujanWeil.Arith.TDichR4_P3

/-!
# Leaf A19 (albanese): assembly of `ThetaAlbaneseLvl` from leaf A10

`A10Statement K` packages leaf A10 (`DifferenceMapDivisor`) for every abelian surface `B` over
`K̄`, every theta curve `T` presented (A1 form) as the zero scheme of a nonzero section `s₀` of an
invertible `L₀`, and every site datum.

* `isJacobianOf_of_A10`: for an abelian surface `B`, a twist `ψ` of `π_B` and a `ψ`-stable theta
  curve, `(B, π_B) ≅ (Pic⁰_X, F_Ψ)`. Proof: A2 (`exists_zeroScheme_psi_pullback_iso'`) gives
  `L₀, s₀, j` and `ψ^*L₀ ≅ L₀`; `φ_B` (A7) is a birational (A15) surjective (A17) homomorphism,
  hence an isomorphism (A16); `e = φ_B⁻¹` is a homomorphism (A18) and A12
  (`π_B ≫ φ_B = φ_B ≫ F_Ψ`) gives `e ≫ π_B = F_Ψ ≫ e`.
* `thetaAlbaneseLvl_of_A10 : A10Statement K → ThetaAlbaneseLvl K`, using `dim G.B = 2`
  (`TDichR4P3.abDim_B`). The translate `y` and the section `t` of `ThetaAlbaneseLvl` are not
  needed: the theta data is re-derived from `T.isTheta` by A1/A2.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.TAlbR10

open RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ RamanujanWeil.Arith.Deuring.Geom.G7.PrincipalFin
  RamanujanWeil.Arith.TAlbR2 RamanujanWeil.Arith.TAlbR5 RamanujanWeil.Arith.TAlbR6
  RamanujanWeil.Arith.TAlbR8 RamanujanWeil.Arith.TAlbR9 Stacks.PicardFunctor

set_option linter.unusedSectionVars false

variable (K : Type u) [Field K] [Fintype K]

/-- **Leaf A10, packaged.** For every abelian surface `B` over `K̄`, every theta curve `T ⊆ B`
which is (A1 form) `X ≅ Z(s₀) ↪ B` for a nonzero section `s₀` of an invertible `L₀`, and every
big fppf site datum, the difference-map divisor identity holds. -/
def A10Statement : Prop :=
  ∀ (B : Over (Spec (.of (AlgebraicClosure K)))) [GrpObj B] [IsCommMonObj B]
    [AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) B],
    Stacks.Groupoids.abelianVarietyDimension B = 2 →
    ∀ (T : ThetaCurveGeom B) (S : BigFppfSite.{u}) (hX : S.Contains T.X)
      (hk : S.Contains (Spec (.of (AlgebraicClosure K)))) (f : S.obj hX ⟶ S.obj hk)
      (hf : S.inclusion.map f = T.incl ≫ B.hom)
      [IsCurve (AlgebraicClosure K) (S.inclusion.map f)]
      [GeometricallyIrreducible (S.inclusion.map f)] [Smooth (S.inclusion.map f)]
      [IsProper (S.inclusion.map f)] [IsProjectiveVariety (AlgebraicClosure K) (S.inclusion.map f)]
      [(picardFunctor S hX hk f).IsRepresentable]
      (L₀ : B.left.Modules)
      (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)
      (s₀ : Γ(L₀, ⊤)) (_ : s₀ ≠ 0)
      (j : T.X ≅ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subscheme),
      T.incl = j.hom ≫ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subschemeι →
      DifferenceMapDivisor T S hX hk f hf L₀ hL

variable {K}

/-- **A19 for an abelian surface.** Given leaf A10, a `ψ`-stable theta curve on an abelian
surface `B` is the Jacobian, Frobenius-equivariantly. -/
theorem isJacobianOf_of_A10 (hA : A10Statement K)
    (B : Over (Spec (.of (AlgebraicClosure K)))) [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) B]
    (hB : Stacks.Groupoids.abelianVarietyDimension B = 2)
    (πB : B ⟶ B) [IsMonHom πB] (ψ : B.left ≅ B.left) (hψ : IsTwist πB ψ)
    (T : ThetaCurveGeom B) (Ψ : T.X ⟶ T.X) (hΨi : IsIso Ψ) (h : Ψ ≫ T.incl = T.incl ≫ ψ.hom) :
    IsJacobianOf K (T.incl ≫ B.hom) Ψ (T.hΨ h hψ.base) T.σ T.hσ B πB := by
  intro S hX hk f hf _ _ _ _ _ _
  have : IsCommMonObj B := isCommMonObj_of_isProper_of_geometricallyIntegral B
  obtain ⟨L₀, hL₀, s₀, hs₀, j, hj, hψL⟩ := T.exists_zeroScheme_psi_pullback_iso' ψ h
  have hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀ := hL₀
  have hD := hA B hB T S hX hk f hf L₀ hL s₀ hs₀ j hj
  have := isAbelianVariety_jacobian S hX hk f T.σ (hσf T S hX hk f hf)
  have := isMonHom_phiB S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL (curveToB T S hX hk f hf)
  have : IsIso (phiB S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL (curveToB T S hX hk f hf)) :=
    TAlbR2A16.isIso_of_isBirational_of_isMonHom _
      (isBirational_phiB T S hX hk f hf L₀ hL hB hD) (surjective_phiB' T S hX hk f hf L₀ hL hD)
  have hfrob := πB_comp_phiB_curveToB S T hX hk f hf L₀ hL hψ hψL h
  refine ⟨(asIso (phiB S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL
    (curveToB T S hX hk f hf))).symm, TAlb0.isMonHom_inv (asIso _), ?_⟩
  rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
  exact hfrob

/-- **Leaf A19 (assembly): `ThetaAlbaneseLvl` from leaf A10.** The level quotient `G.B` is an
abelian surface (`TDichR4P3.abDim_B`), so `isJacobianOf_of_A10` applies. -/
theorem thetaAlbaneseLvl_of_A10 (hA : A10Statement K) :
    RamanujanWeil.Arith.Deuring.Geom.G7.LevelIface.ThetaAlbaneseLvl K := by
  intro W W' _ _ S S' _ _ _ ℓ hℓ _ _ v hv n G P ψ hψ _ _ _ y T _ _ Ψ hΨ hh
  exact isJacobianOf_of_A10 hA G.B (RamanujanWeil.Arith.Deuring.Geom.G7.TDichR4P3.abDim_B hℓ G)
    _ ψ hψ T Ψ hΨ hh

end RamanujanWeil.Arith.TAlbR10

