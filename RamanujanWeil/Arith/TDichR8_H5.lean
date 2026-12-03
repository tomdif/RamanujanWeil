import RamanujanWeil.Arith.TDichR7_H1
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BirationalGenus
import StacksFrontier.AlgebraicGeometry.Curves.NormalRegular
import StacksFrontier.AlgebraicGeometry.InvertibleFunctions.ProperVariety
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal
import StacksFrontier.AlgebraicGeometry.Variety.Curve.RegularCompactification
import StacksFrontier.AlgebraicGeometry.Variety.OneDimensional.NormalizationOverField
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.NormalTFAE

/-!
# Leaf H5 (dichotomy) — `Θ` smooth, or its normalization has genus `≤ 1`

Let `X` be an integral proper scheme of dimension `≤ 1` over an algebraically closed field `k`,
and `ν : X^ν ⟶ X` its normalization. Then

* `g(X^ν) ≤ g(X)` ([Stacks, Tag 0CE4]: `ν` is proper and birational);
* if `g(X^ν) = g(X)` then `X` is smooth over `k`: `H⁰(X^ν, 𝒪) = k` (proper variety over
  `k = k̄`), so `H⁰(X) → H⁰(X^ν)` is onto, and the equality case of Tag 0CE4 makes `ν` an
  isomorphism; so `X` is normal of dimension `≤ 1`, hence regular, hence smooth over the
  perfect field `k`.

So `X` is smooth or `g(X^ν) < g(X)` (`smooth_or_genus_normalization_lt`). Applied to an integral
theta divisor `Θ = Z(t)` on the level quotient (genus 2 by leaf H1): `Θ` is smooth over `K̄`, or
its normalization has genus `≤ 1` (`theta_smooth_or_low_level`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace RamanujanWeil.Arith.TDichR8

section Generic

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (g : X ⟶ Spec (.of k))

/-- **[Stacks, Tag 0CE4] for the normalization of an integral proper curve over `k = k̄`.**
The genus of the normalization is at most the genus, and equality forces `X` smooth over `k`. -/
theorem genus_normalization_le_and_smooth_of_eq [IsProper g] [IsIntegral X]
    (hX : topologicalKrullDim X ≤ 1) :
    genus (normalizationOverField k g ≫ g) ≤ genus g ∧
      (genus (normalizationOverField k g ≫ g) = genus g → Smooth g) := by
  have hfin := finite_irreducibleComponents_of_locallyOfFiniteType k g
  have : IsFinite (normalizationOverField k g) := isFinite_normalizationOverField k g
  have hbir : IsBirational (normalizationOverField k g) := Scheme.isBirational_normalization X hfin
  have : IsProper (normalizationOverField k g ≫ g) := isProper_normalizationOverField_comp k g
  refine ⟨genus_le_of_isProper_of_isBirational k g _ hbir hX, fun heq => ?_⟩
  have hsurj : Function.Surjective (normalizationOverField k g).appTop.hom := by
    have : IsProperVariety k (normalizationOverField k g ≫ g) := { }
    have h := surjective_appTop_of_isAlgClosed k (normalizationOverField k g ≫ g)
    rw [Scheme.Hom.comp_appTop] at h
    intro b
    obtain ⟨a, rfl⟩ := h b
    exact ⟨_, rfl⟩
  have : IsIso (normalizationOverField k g) :=
    isIso_of_isProper_of_isBirational_of_genus_eq k g _ hbir hX hsurj heq
  have : IsNormal (X.normalizationScheme hfin) :=
    Scheme.isNormal_normalizationScheme_of_isReduced X hfin
  have : IsNormal X := isNormal_of_iso (asIso (normalizationOverField k g)).symm
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  have hreg := isRegular_of_isNormal_of_topologicalKrullDim_le_one X hX
  exact smooth_of_isRegular_of_perfectField k g hreg

/-- **Smooth, or the genus drops under normalization.** -/
theorem smooth_or_genus_normalization_lt [IsProper g] [IsIntegral X]
    (hX : topologicalKrullDim X ≤ 1) :
    Smooth g ∨ genus (normalizationOverField k g ≫ g) < genus g := by
  obtain ⟨hle, hsm⟩ := genus_normalization_le_and_smooth_of_eq g hX
  rcases hle.lt_or_eq with h | h
  · exact Or.inr h
  · exact Or.inl (hsm h)

/-- **Leaf H5 (generic form).** An integral proper curve of genus `2` over `k = k̄` is smooth, or
its normalization has genus `≤ 1`. -/
theorem smooth_or_low_of_genus_eq_two [IsProper g] [IsIntegral X]
    (hX : topologicalKrullDim X ≤ 1) (hg : genus g = 2) :
    Smooth g ∨ genus (normalizationOverField k g ≫ g) ≤ 1 := by
  rcases smooth_or_genus_normalization_lt g hX with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

end Generic

section Surface

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **Leaf H5 on an abelian surface.** For `B` an abelian surface over `k = k̄` with
`dim B ≤ 2`, `M` invertible and `0 ≠ t ∈ Γ(B, M)` with integral zero scheme `Θ = Z(t)` of genus
`2`: `Θ` is smooth over `k`, or its normalization has genus `≤ 1`. -/
theorem theta_smooth_or_low (B : Over (Spec (.of k))) [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety k B] (hdim : topologicalKrullDim B.left ≤ (2 : ℕ))
    (M : B.left.Modules) [SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 M]
    (t : Γ(M, ⊤)) (ht : t ≠ 0)
    (hint : IsIntegral (Stacks.RegularSectionSequence.zeroScheme B.left M t).subscheme)
    (hg : genus ((Stacks.RegularSectionSequence.zeroScheme B.left M t).subschemeι ≫ B.hom) = 2) :
    Smooth ((Stacks.RegularSectionSequence.zeroScheme B.left M t).subschemeι ≫ B.hom) ∨
      genus (normalizationOverField k
          ((Stacks.RegularSectionSequence.zeroScheme B.left M t).subschemeι ≫ B.hom) ≫
        (Stacks.RegularSectionSequence.zeroScheme B.left M t).subschemeι ≫ B.hom) ≤ 1 := by
  have : IsIntegral B.left := GeometricallyIntegral.isIntegral_of_subsingleton B.hom
  have hdΘ := TDich3.topologicalKrullDim_theta_le k B.hom M (by simpa using hdim) t ht
  exact smooth_or_low_of_genus_eq_two _ (by exact_mod_cast hdΘ) hg

end Surface

end RamanujanWeil.Arith.TDichR8

open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace RamanujanWeil.Arith.Deuring.Geom.G7.TDichR8H5

section Level

set_option linter.unusedSectionVars false

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil
  RamanujanWeil.Arith.Deuring.Geom.G7.LevelIface Stacks.Groupoids
  RamanujanWeil.Arith.Deuring.Geom.G7.TDichR4P3 RamanujanWeil.Arith.TDichR5G1
  RamanujanWeil.Arith.Deuring.Geom.G7.TDichR5G1 RamanujanWeil.Arith.TDichR6G4
  RamanujanWeil.Arith.Deuring.Geom.G7.TDichR6G4 RamanujanWeil.Arith.Deuring.Geom.G7.TDichR7H1

variable {K : Type u} [Field K] [Fintype K] {W W' : WeierstrassCurve K} [W.IsElliptic]
  [W'.IsElliptic] {S : Jac.JacSite W} {S' : Jac.JacSite W'}

/-- **Leaf H5 (dichotomy): `Θ` smooth or its normalization has genus `≤ 1`.** For the level
quotient `B = (J × J')/Γ_n` with its level polarization `L = P.L` and `0 ≠ t ∈ Γ(B, L)` whose zero
scheme `Θ = Z(t)` is integral (so `genus Θ = 2`, leaf H1): `Θ` is smooth over `K̄`, or the
normalization `Θ^ν → Θ` has genus `≤ 1`. -/
theorem theta_smooth_or_low_level {ℓ : ℕ} (hℓ : ℓ.Prime) (hk : IsUnit (ℓ : AlgebraicClosure K))
    {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))}
    {hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)} {n : ℕ} {G : Glue (Γ ℓ v n)}
    (P : LevelPolarization S S' v hv n G) :
    letI := isInvertible_L P
    ∀ (t : Γ(P.L, ⊤)) (_ : t ≠ 0),
      IsIntegral (Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subscheme →
      Smooth ((Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subschemeι ≫ G.B.hom) ∨
        genus (normalizationOverField (AlgebraicClosure K)
            ((Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subschemeι ≫ G.B.hom) ≫
          (Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subschemeι ≫ G.B.hom) ≤ 1 := by
  let := isInvertible_L P
  intro t ht hint
  exact TDichR8.theta_smooth_or_low G.B (topologicalKrullDim_B hℓ G).le P.L t ht hint
    (genus_theta_level hℓ hk P t ht hint)

/-- **Leaf H5 combined with leaves G4 and H1.** If `Θ = Z(t)` has a unique one-dimensional
component, of multiplicity one, then `Θ` is smooth or its normalization has genus `≤ 1`. -/
theorem theta_smooth_or_low_level_of_mult {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hk : IsUnit (ℓ : AlgebraicClosure K))
    {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))}
    {hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)} {n : ℕ} {G : Glue (Γ ℓ v n)}
    (P : LevelPolarization S S' v hv n G) :
    letI := isInvertible_L P
    haveI := isIntegral_B G
    ∀ (t : Γ(P.L, ⊤)) (_ : t ≠ 0),
      (∃ W, (∀ W', W' = W) ∧ compMult P.L t W = 1) →
      Smooth ((Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subschemeι ≫ G.B.hom) ∨
        genus (normalizationOverField (AlgebraicClosure K)
            ((Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subschemeι ≫ G.B.hom) ≫
          (Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subschemeι ≫ G.B.hom) ≤ 1 := by
  let := isInvertible_L P
  have := isIntegral_B G
  intro t ht h
  exact theta_smooth_or_low_level hℓ hk P t ht (theta_integral_level hℓ P t ht h).1

end Level

end RamanujanWeil.Arith.Deuring.Geom.G7.TDichR8H5
