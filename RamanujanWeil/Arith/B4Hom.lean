import RamanujanWeil.Arith.B4Coord
import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClassInjective
import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.GenericPoint

/-!
# Multiplication by a rational function as a map of invertible modules (bridge B4, part 2)

On a normal locally Noetherian integral scheme, for invertible modules `G, F` with regular
meromorphic sections `s_G, s_F` and a rational function `f` with `div f + div s_F ≥ div s_G`
along every prime divisor, multiplication by `f` on generic stalks extends to a morphism
`φ : G ⟶ F` ([Stacks, Tag 0AY7]), and `ρ_F(φ t) = f · ρ_G(t)` on global sections
(`exists_hom_mul`).
-/

universe u

open AlgebraicGeometry CategoryTheory Opposite Order

noncomputable section

namespace RamanujanWeil.B4

open Stacks.Zeta Stacks.AlgebraicGeometry.ReflexiveModules

variable (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] (F G : X.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property F]
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property G]
  (sF : MeromorphicSection X.sheaf F) (hsF : IsRegularMeromorphicSection X.sheaf F sF)
  (sG : MeromorphicSection X.sheaf G) (hsG : IsRegularMeromorphicSection X.sheaf G sG)

/-- The `K`-linear map `a v_G ↦ (f a) v_F` of generic stalks. -/
def mulT (f : X.functionField) :
    G.presheaf.stalk (genericPoint X) →ₗ[X.functionField] F.presheaf.stalk (genericPoint X) :=
  f • ((genericBasisEquiv X F sF hsF).toLinearMap ∘ₗ (genericBasisEquiv X G sG hsG).symm.toLinearMap)

lemma mulT_smul_genericValue (f a : X.functionField) :
    mulT X F G sF hsF sG hsG f (a • genericValue X G sG) = (f * a) • genericValue X F sF := by
  have h : (genericBasisEquiv X G sG hsG).symm (a • genericValue X G sG) = a := by
    rw [← genericBasisEquiv_apply X G sG hsG, LinearEquiv.symm_apply_apply]
  simp only [mulT, LinearMap.smul_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, h, genericBasisEquiv_apply, smul_smul]

/-- **Multiplication by `f` extends to a module map.** -/
theorem exists_hom_mul (f : X.functionField) (hf : f ≠ 0)
    (hdvr : ∀ Z : PrimeDivisor X, IsDiscreteValuationRing (X.presheaf.stalk Z.genericPoint))
    (hdiv : ∀ Z : PrimeDivisor X, orderOfVanishingMeromorphic X G sG hsG Z ≤
      X.ord f Z.genericPoint + orderOfVanishingMeromorphic X F sF hsF Z) :
    ∃ φ : G ⟶ F, stalkMapOfHom φ (genericPoint X) (genericValue X G sG) =
      f • genericValue X F sF := by
  have : _root_.SheafOfModules.IsCoherent F :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X F
  have : _root_.SheafOfModules.IsCoherent G :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X G
  obtain ⟨φ, hφ⟩ := exists_hom_of_mapsTo_stalkSpecializes X F G
    (isReflexive_of_isInvertible X F) (mulT X F G sF hsF sG hsG f) (fun x hx => by
      have hcoh : coheight x = 1 := by
        rw [ringKrullDim_stalk_eq_coheight] at hx
        exact_mod_cast hx
      set Z := PrimeDivisor.ofCoheightOne x hcoh
      have hZ : Z.genericPoint = x := PrimeDivisor.genericPoint_ofCoheightOne x hcoh
      have := hdvr Z
      rintro _ ⟨m, rfl⟩
      set m' := G.presheaf.stalkSpecializes
        ((genericPoint_spec X).specializes (Set.mem_univ x)) m
      obtain ⟨a, ha⟩ : ∃ a, m' = a • genericValue X G sG :=
        ⟨(genericBasisEquiv X G sG hsG).symm m', by
          rw [← genericBasisEquiv_apply X G sG hsG, LinearEquiv.apply_symm_apply]⟩
      rw [ha, mulT_smul_genericValue]
      by_cases ha0 : a = 0
      · rw [ha0, mul_zero, zero_smul]
        exact ⟨0, map_zero _⟩
      have hmem : a • genericValue X G sG ∈ Set.range (G.presheaf.stalkSpecializes
          ((genericPoint_spec X).specializes (Set.mem_univ Z.genericPoint))) := by
        rw [hZ, ← ha]; exact ⟨m, rfl⟩
      have h1 := (mem_range_stalkSpecializes_iff X G sG hsG Z ha0).1 hmem
      have h2 := (mem_range_stalkSpecializes_iff X F sF hsF Z (mul_ne_zero hf ha0)).2 (by
        rw [Scheme.ord_mul hf ha0]
        have := hdiv Z
        omega)
      rwa [hZ] at h2)
  refine ⟨φ, ?_⟩
  rw [hφ, ← one_smul X.functionField (genericValue X G sG), mulT_smul_genericValue, mul_one]

/-- **Coordinates of the multiplication map.** -/
theorem exists_hom_mul_coord (f : X.functionField) (hf : f ≠ 0)
    (hdvr : ∀ Z : PrimeDivisor X, IsDiscreteValuationRing (X.presheaf.stalk Z.genericPoint))
    (hdiv : ∀ Z : PrimeDivisor X, orderOfVanishingMeromorphic X G sG hsG Z ≤
      X.ord f Z.genericPoint + orderOfVanishingMeromorphic X F sF hsF Z) :
    ∃ φ : G ⟶ F, ∀ t : Γ(G, ⊤),
      genericCoord X F sF hsF (Scheme.Modules.Hom.app φ ⊤ t) = f * genericCoord X G sG hsG t := by
  obtain ⟨φ, hφ⟩ := exists_hom_mul X F G sF hsF sG hsG f hf hdvr hdiv
  exact ⟨φ, genericCoord_hom X F G sF hsF sG hsG φ f hφ⟩

end RamanujanWeil.B4

#print axioms RamanujanWeil.B4.exists_hom_mul_coord
