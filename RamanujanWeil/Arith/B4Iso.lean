import RamanujanWeil.Arith.B4Aut

/-!
# Theta isomorphisms on a curve (bridge B4, part 8)

Let `(L, s)` be an invertible module on a smooth proper curve with `div s = D`, `τ` an
automorphism, and `f ≠ 0` with `D ∘ τ = D + div f`. Then multiplication by `f` is an isomorphism
`Φ : L|_τ ≅ L` (`exists_thetaIso`), and on global sections
`ρ(Φ(t|_τ)) = f · τ^♯ ρ(t)`.
-/

universe u

open AlgebraicGeometry CategoryTheory Opposite Order

noncomputable section

namespace RamanujanWeil.B4

open Stacks.Zeta Stacks.AlgebraicGeometry.ReflexiveModules

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {C : Scheme.{u}} (g : C ⟶ Spec (.of Ω))
  [IsProper g] [Smooth g] [IsCurve Ω g] [IsLocallyNoetherian C]
  (τ : C ⟶ C) [IsIso τ]

set_option linter.unusedSectionVars false

omit [IsAlgClosed Ω] [IsProper g] [Smooth g] in
lemma genericPoint_primeDivisorOfClosedPoint (y : ClosedPoint C) :
    (primeDivisorOfClosedPoint g y).genericPoint = y.1 :=
  PrimeDivisor.genericPoint_ofCoheightOne _ _

lemma genericPoint_closedPointOfPrimeDivisor (Z : PrimeDivisor C) :
    (closedPointOfPrimeDivisor g Z).1 = Z.genericPoint := by
  have h := congrArg PrimeDivisor.genericPoint
    (primeDivisorOfClosedPoint_closedPointOfPrimeDivisor g Z)
  rwa [genericPoint_primeDivisorOfClosedPoint] at h

lemma eq_primeDivisorOfClosedPoint (Z : PrimeDivisor C) :
    Z = primeDivisorOfClosedPoint g (closedPointOfPrimeDivisor g Z) :=
  (primeDivisorOfClosedPoint_closedPointOfPrimeDivisor g Z).symm

omit [IsAlgClosed Ω] [IsProper g] [Smooth g] in
lemma ord_inv_eq (x : C) {u : C.functionField} (hu : u ≠ 0) : C.ord u⁻¹ x = -C.ord u x := by
  have := Scheme.ord_mul (x := x) hu (inv_ne_zero hu)
  rw [mul_inv_cancel₀ hu, Stacks.BombieriStepanov.scheme_ord_one] at this
  omega

variable {D : ClosedPoint C →₀ ℤ} (LD : LineWithDivisor g D)

/-- The order of `s` along a prime divisor is `D` at its closed point. -/
lemma ord_LD (Z : PrimeDivisor C) :
    orderOfVanishingMeromorphic C LD.L LD.s LD.hs Z = D (closedPointOfPrimeDivisor g Z) := by
  have h := DFunLike.congr_fun LD.div (closedPointOfPrimeDivisor g Z)
  rw [← h, sectionDivisor_apply, ← eq_primeDivisorOfClosedPoint]

instance : AlgebraicGeometry.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property
    (LD.L.restrict τ) :=
  isInvertible_restrict_openImmersion τ LD.L

/-- The order of the restricted section. -/
lemma ord_restrict_LD (Z : PrimeDivisor C) :
    orderOfVanishingMeromorphic C (LD.L.restrict τ) (restrictMeromorphicSection τ LD.L LD.s)
        (isRegularMeromorphicSection_restrictMeromorphicSection τ LD.L LD.s LD.hs) Z =
      pullDiv τ D (closedPointOfPrimeDivisor g Z) := by
  set x := closedPointOfPrimeDivisor g Z
  rw [orderOfVanishingMeromorphic_restrict τ LD.L LD.s LD.hs
      (primeDivisorOfClosedPoint g (ptEquiv τ x)) Z (by
        rw [genericPoint_primeDivisorOfClosedPoint, ← genericPoint_closedPointOfPrimeDivisor g Z]
        rfl),
    ord_LD g LD, closedPointOfPrimeDivisor_primeDivisorOfClosedPoint, pullDiv_apply]

/-- **The theta isomorphism.** -/
theorem exists_thetaIso {f : C.functionField} (hf : f ≠ 0)
    (hdiv : pullDiv τ D = D + divOf g hf) :
    ∃ Φ : LD.L.restrict τ ≅ LD.L,
      stalkMapOfHom Φ.hom (genericPoint C)
          (genericValue C (LD.L.restrict τ) (restrictMeromorphicSection τ LD.L LD.s)) =
        f • genericValue C LD.L LD.s ∧
      ∀ t : Γ(LD.L, ⊤),
        genericCoord C LD.L LD.s LD.hs (Scheme.Modules.Hom.app Φ.hom ⊤
            (show Γ(LD.L.restrict τ, ⊤) from
              LD.L.presheaf.map (homOfLE (le_top : τ ''ᵁ (⊤ : C.Opens) ≤ ⊤)).op t)) =
          f * Stacks.Chow.functionFieldEquiv_openImmersion τ (genericCoord C LD.L LD.s LD.hs t) := by
  have := isNormal_of_curve g
  set sG := restrictMeromorphicSection τ LD.L LD.s
  have hsG := isRegularMeromorphicSection_restrictMeromorphicSection τ LD.L LD.s LD.hs
  have hdvr : ∀ Z : PrimeDivisor C, IsDiscreteValuationRing (C.presheaf.stalk Z.genericPoint) :=
    fun Z => Stacks.BombieriStepanov.isDiscreteValuationRing_stalk_of_coheight_eq_one g _
      (PrimeDivisor.coheight_genericPoint Z)
  have hval : ∀ Z : PrimeDivisor C, C.ord f Z.genericPoint =
      pullDiv τ D (closedPointOfPrimeDivisor g Z) - D (closedPointOfPrimeDivisor g Z) := by
    intro Z
    have h := DFunLike.congr_fun hdiv (closedPointOfPrimeDivisor g Z)
    simp only [Finsupp.coe_add, Pi.add_apply, divOf_apply] at h
    rw [genericPoint_closedPointOfPrimeDivisor] at h
    omega
  obtain ⟨φ, hφ⟩ := exists_hom_mul C LD.L (LD.L.restrict τ) LD.s LD.hs sG hsG f hf hdvr
    (fun Z => by rw [ord_restrict_LD g τ LD, ord_LD g LD, hval]; omega)
  obtain ⟨ψ, hψ⟩ := exists_hom_mul C (LD.L.restrict τ) LD.L sG hsG LD.s LD.hs f⁻¹ (inv_ne_zero hf)
    hdvr (fun Z => by
      rw [ord_restrict_LD g τ LD, ord_LD g LD, ord_inv_eq g _ hf, hval]; omega)
  have hbasis : ∀ {M : C.Modules}
      [AlgebraicGeometry.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property M]
      (σ : MeromorphicSection C.sheaf M) (hσ : IsRegularMeromorphicSection C.sheaf M σ)
      (m : M.presheaf.stalk (genericPoint C)), ∃ a : C.functionField, m = a • genericValue C M σ :=
    fun σ hσ m => ⟨(genericBasisEquiv C _ σ hσ).symm m, by
      rw [← genericBasisEquiv_apply C _ σ hσ, LinearEquiv.apply_symm_apply]⟩
  have h1 : φ ≫ ψ = 𝟙 _ := hom_ext_of_genericStalk C _ _ fun m => by
    obtain ⟨a, rfl⟩ := hbasis sG hsG m
    rw [stalkMapOfHom_comp_apply, Stacks.AlgebraicGeometry.ReflexiveEquivalence.stalkMapOfHom_smul,
      hφ, smul_smul, Stacks.AlgebraicGeometry.ReflexiveEquivalence.stalkMapOfHom_smul, hψ,
      smul_smul, stalkMapOfHom_id_apply, mul_assoc, mul_inv_cancel₀ hf, mul_one]
  have h2 : ψ ≫ φ = 𝟙 _ := hom_ext_of_genericStalk C _ _ fun m => by
    obtain ⟨a, rfl⟩ := hbasis LD.s LD.hs m
    rw [stalkMapOfHom_comp_apply, Stacks.AlgebraicGeometry.ReflexiveEquivalence.stalkMapOfHom_smul,
      hψ, smul_smul, Stacks.AlgebraicGeometry.ReflexiveEquivalence.stalkMapOfHom_smul, hφ,
      smul_smul, stalkMapOfHom_id_apply, mul_assoc, inv_mul_cancel₀ hf, mul_one]
  refine ⟨⟨φ, ψ, h1, h2⟩, hφ, fun t => ?_⟩
  rw [genericCoord_hom C LD.L (LD.L.restrict τ) LD.s LD.hs sG hsG φ f hφ,
    genericCoord_restrict τ LD.L LD.s LD.hs t]

end RamanujanWeil.B4

#print axioms RamanujanWeil.B4.exists_thetaIso
