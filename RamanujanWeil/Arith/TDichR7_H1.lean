import RamanujanWeil.Arith.TDichR6_A4
import RamanujanWeil.Arith.TDichR6_G4
import RamanujanWeil.Arith.TDichR4_P3
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.RiemannRoch
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ProperGlobalSections
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral

/-!
# Leaf H1 (dichotomy) — `genus Θ = 2` when `Θ` is integral

Let `B` be an abelian surface over an algebraically closed field `k`, `M` an invertible
`𝒪_B`-module and `0 ≠ t ∈ Γ(B, M)`, `Θ := Z(t)`. If `Θ` is integral then

  `2 · g(Θ) = 2 + M·M`,

where `g(Θ) = dim_k H¹(Θ, 𝒪_Θ)` is the genus of [Stacks, Tag 0BY7]. Indeed:

* `t` is a regular section (`B` integral), so leaf A4 gives `2 χ(𝒪_Θ) = −M·M`;
* `Θ` is proper, of dimension `≤ 1` (leaf A5), and integral over `k = k̄`, hence geometrically
  integral, hence `H⁰(Θ, 𝒪_Θ) = k`; so `χ(𝒪_Θ) = 1 − g(Θ)` (Riemann–Roch, `H^{≥2} = 0`).

On the level quotient `B = (J × J')/Γ_n` with its level polarization `L`, leaf P3 gives
`L·L = 2`, so `g(Θ) = 2` (`genus_theta_level`); combined with leaf G4, this holds as soon as
`Θ` has a unique one-dimensional component, of multiplicity one (`genus_theta_level_of_mult`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

universe u

noncomputable section

namespace RamanujanWeil.Arith.TDichR7

section Generic

/-- **`2 g = 2 − 2χ`** for an integral proper scheme of dimension `≤ 1` over an algebraically
closed field: if `2 χ(𝒪_Y) = −c` then `2 g(Y) = 2 + c`. -/
theorem two_mul_genus_of_two_mul_chi {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of k)) [IsProper g] [IsIntegral Y] (hY : topologicalKrullDim Y ≤ 1) (c : ℤ)
    (h : 2 * @eulerCharacteristic k _ Y g _ (SheafOfModules.unit Y.ringCatSheaf)
        (Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k g) = - c) :
    2 * (genus g : ℤ) = 2 + c := by
  have : GeometricallyIrreducible g :=
    geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k _ _
  have : GeometricallyReduced g := geometricallyReduced_of_isReduced _
  have : GeometricallyIntegral g :=
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _
  have := isIso_globalSections_of_geometricallyIntegral k g
  have hRR := eulerCharacteristic_unit_eq_one_sub_genus k g hY
  rw [hRR] at h
  linarith

end Generic

section Surface

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **Leaf H1 (generic form).** On an abelian surface `B` over `k = k̄`, for `M` invertible and
`0 ≠ t ∈ Γ(B, M)` with integral zero scheme `Θ = Z(t)`: `2 g(Θ) = 2 + M·M`. -/
theorem two_mul_genus_theta (B : Over (Spec (.of k))) [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety k B] (h2 : Stacks.Groupoids.abelianVarietyDimension B = 2)
    (hdim : topologicalKrullDim B.left ≤ (2 : ℕ))
    (M : B.left.Modules) [SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 M]
    (t : Γ(M, ⊤)) (ht : t ≠ 0)
    (hint : IsIntegral (Stacks.RegularSectionSequence.zeroScheme B.left M t).subscheme) :
    2 * (genus ((Stacks.RegularSectionSequence.zeroScheme B.left M t).subschemeι ≫ B.hom) : ℤ) =
      2 + intersectionNumber k B.hom (𝟙 _) 2 hdim ![M, M] := by
  have : IsIntegral B.left := GeometricallyIntegral.isIntegral_of_subsingleton B.hom
  have hdΘ := TDich3.topologicalKrullDim_theta_le k B.hom M (by simpa using hdim) t ht
  obtain ⟨s, rfl⟩ : ∃ s : M.sections, s.eval (op ⊤) = t := by
    refine ⟨M.val.sectionsMk
      (fun U => M.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op t) (by
        intro U V f
        show M.presheaf.map f (M.presheaf.map (homOfLE le_top).op t) =
          M.presheaf.map (homOfLE le_top).op t
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        rfl), ?_⟩
    show M.presheaf.map (𝟙 (op ⊤)) t = t
    simp
  have hs := isRegularSection_of_eval_top_ne_zero M s ht
  have hA4 := TDichR6.chi_zeroScheme B h2 hdim M s hs
  exact two_mul_genus_of_two_mul_chi _ (by exact_mod_cast hdΘ) _ hA4

end Surface

end RamanujanWeil.Arith.TDichR7

open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace RamanujanWeil.Arith.Deuring.Geom.G7.TDichR7H1

section Level

set_option linter.unusedSectionVars false

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil
  RamanujanWeil.Arith.Deuring.Geom.G7.LevelIface Stacks.Groupoids
  RamanujanWeil.Arith.Deuring.Geom.G7.TDichR4P3 RamanujanWeil.Arith.TDichR5G1
  RamanujanWeil.Arith.Deuring.Geom.G7.TDichR5G1 RamanujanWeil.Arith.TDichR6G4
  RamanujanWeil.Arith.Deuring.Geom.G7.TDichR6G4

variable {K : Type u} [Field K] [Fintype K] {W W' : WeierstrassCurve K} [W.IsElliptic]
  [W'.IsElliptic] {S : Jac.JacSite W} {S' : Jac.JacSite W'}

/-- **Leaf H1 (dichotomy): `genus Θ = 2` when `Θ` is integral.** For the level quotient
`B = (J × J')/Γ_n` (`ℓ` prime, invertible in `K̄`) with its level polarization `L = P.L`, and
`0 ≠ t ∈ Γ(B, L)` whose zero scheme `Θ = Z(t)` is integral, the genus
`dim_{K̄} H¹(Θ, 𝒪_Θ)` of `Θ` over `K̄` is `2`. -/
theorem genus_theta_level {ℓ : ℕ} (hℓ : ℓ.Prime) (hk : IsUnit (ℓ : AlgebraicClosure K))
    {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))}
    {hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)} {n : ℕ} {G : Glue (Γ ℓ v n)}
    (P : LevelPolarization S S' v hv n G) :
    letI := isInvertible_L P
    ∀ (t : Γ(P.L, ⊤)) (_ : t ≠ 0),
      IsIntegral (Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subscheme →
      genus ((Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subschemeι ≫ G.B.hom) = 2 := by
  letI := isInvertible_L P
  intro t ht hint
  have hP3 := L_sq_eq_two hℓ hk P
  have hH := TDichR7.two_mul_genus_theta G.B (abDim_B hℓ G) (topologicalKrullDim_B hℓ G).le
    P.L t ht hint
  rw [hP3] at hH
  omega

/-- **Leaf H1 combined with leaf G4.** If `Θ = Z(t)` has a unique one-dimensional component, of
multiplicity one, then `Θ` is integral and `genus Θ = 2`. -/
theorem genus_theta_level_of_mult {ℓ : ℕ} (hℓ : ℓ.Prime) (hk : IsUnit (ℓ : AlgebraicClosure K))
    {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))}
    {hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)} {n : ℕ} {G : Glue (Γ ℓ v n)}
    (P : LevelPolarization S S' v hv n G) :
    letI := isInvertible_L P
    haveI := isIntegral_B G
    ∀ (t : Γ(P.L, ⊤)) (_ : t ≠ 0),
      (∃ W, (∀ W', W' = W) ∧ compMult P.L t W = 1) →
      genus ((Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subschemeι ≫ G.B.hom) = 2 := by
  letI := isInvertible_L P
  haveI := isIntegral_B G
  intro t ht h
  exact genus_theta_level hℓ hk P t ht (theta_integral_level hℓ P t ht h).1

end Level

end RamanujanWeil.Arith.Deuring.Geom.G7.TDichR7H1

