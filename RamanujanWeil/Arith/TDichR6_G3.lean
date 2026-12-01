import RamanujanWeil.Arith.TDichR5_G1
import RamanujanWeil.Arith.TDichR4_G2
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorIntersectionProper
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PicardForm

/-!
# Leaf G3 (dichotomy): the multiplicity-2 case of the trichotomy is impossible

Let `X` be an integral surface, smooth and proper over a field `k`, `L` an invertible
`𝒪_X`-module and `0 ≠ t ∈ Γ(X, L)`, `Θ := Z(t)`. Suppose `Θ` has a single top-dimensional
integral component `W`, of multiplicity `m_W = 2` and degree `L · W = 1`. This is impossible:

* `W` is an integral curve on a smooth surface, hence an effective Cartier divisor (leaf G2);
  put `N := 𝒪_X(W)`;
* by [Stacks, Tag 0BEU] along `Θ`: `(L · N) = (N · Θ)`;
* by [Stacks, Tag 0BES]: `(N · Θ) = m_W (N · W) = 2 (N · W)`;
* by symmetry and Tag 0BEU along `W`: `(L · N) = (N · L) = (L · W) = 1`.

So `1 = 2 (N · W)`, a contradiction.

The generic statement is `not_double`; `not_double_level` specializes it to the level quotient
`B = (J × J')/Γ_n` with its level polarization, in exactly the form of the middle disjunct of
`TDichR5G1.theta_trichotomy_level`, and `theta_dichotomy_level` combines G1 and G3.
-/

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

namespace RamanujanWeil.Arith.TDichR6G3

open RamanujanWeil.Arith.TDichR5G1

attribute [local instance] isCoherent_pushforward_of_isClosedImmersion

/-- Invertibility of the entries of a pair `![A, B]`. -/
theorem isInvertible_pair {X : Scheme.{u}} (A B : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 B] :
    ∀ j : Fin (1 + 1), SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (![A, B] j) := by
  intro j
  fin_cases j
  · show SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A
    infer_instance
  · show SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 B
    infer_instance

attribute [local instance] isInvertible_pair

section Generic

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  [IsIntegral X] (L : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

/-- **[Stacks, Tag 0BEU] along `Θ = Z(t)`:** `(L · N) = (N · Θ)` for every invertible `N`. -/
theorem pair_eq_theta (hd : topologicalKrullDim X ≤ ((1 + 1 : ℕ) : WithBot ℕ∞))
    (t : Γ(L, ⊤)) (ht : t ≠ 0)
    (N : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N] :
    intersectionNumber k f (𝟙 X) (1 + 1) hd ![L, N] =
      intersectionNumber k f (Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι 1
        (TDich3.topologicalKrullDim_theta_le k f L hd t ht) (fun _ => N) := by
  have := TDich3.isEffectiveCartierDivisor_theta L t ht
  rw [intersectionNumber_eq_of_isEffectiveCartierDivisor' k f (𝟙 X) 1 hd ![L, N]
    (Stacks.RegularSectionSequence.zeroScheme X L t) (TDich3.pullbackIdIsoTheta L t ht)]
  simp only [Category.comp_id]
  exact intersectionNumber_eq_of_forall_iso k f _ 1 _ _ _ (fun q => by
    fin_cases q
    exact ⟨Iso.refl _⟩)

omit [IsIntegral X] [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] in
/-- **[Stacks, Tag 0BEU] along an effective Cartier divisor `D`:** for `N ≅ 𝒪(D)`,
`(N · M) = (M · D)`. -/
theorem divisor_pair_eq (hd : topologicalKrullDim X ≤ ((1 + 1 : ℕ) : WithBot ℕ∞))
    (D : X.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor D]
    (N : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N]
    (e : N ≅ (Stacks.Divisors.invertibleSheaf D : X.Modules))
    (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] :
    intersectionNumber k f (𝟙 X) (1 + 1) hd ![N, M] =
      intersectionNumber k f D.subschemeι 1
        (topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k f (𝟙 X) 1
          hd D) (fun _ => M) := by
  rw [intersectionNumber_eq_of_isEffectiveCartierDivisor' k f (𝟙 X) 1 hd ![N, M] D
    ((Scheme.Modules.pullbackId X).app N ≪≫ e)]
  simp only [Category.comp_id]
  exact intersectionNumber_eq_of_forall_iso k f _ 1 _ _ _ (fun q => by
    fin_cases q
    exact ⟨Iso.refl _⟩)

omit [IsIntegral X] in
/-- Symmetry of a two-fold intersection number. -/
theorem pair_symm (hd : topologicalKrullDim X ≤ ((1 + 1 : ℕ) : WithBot ℕ∞))
    (N : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N] :
    intersectionNumber k f (𝟙 X) (1 + 1) hd ![N, L] =
      intersectionNumber k f (𝟙 X) (1 + 1) hd ![L, N] := by
  refine Eq.trans ?_ (intersectionNumber_comp_perm k f (𝟙 X) (1 + 1) hd ![L, N] (Equiv.swap 0 1))
  exact intersectionNumber_eq_of_forall_iso k f _ _ _ _ _ (fun q => by
    fin_cases q
    · exact ⟨eqToIso (by simp)⟩
    · exact ⟨eqToIso (by simp)⟩)

set_option maxHeartbeats 2000000 in
/-- **Leaf G3 (generic form).** On an integral surface `X`, smooth and proper over `k`, with
`L` invertible and `0 ≠ t ∈ Γ(X, L)`, `Θ = Z(t)` cannot consist of a single top-dimensional
component `W` of multiplicity `2` and degree `L · W = 1`. -/
theorem not_double [Smooth f] (hd2 : topologicalKrullDim X = ((1 + 1 : ℕ) : WithBot ℕ∞))
    (t : Γ(L, ⊤)) (ht : t ≠ 0) (W : TopDimIntegralSubscheme (thetaSheaf L t))
    (hall : ∀ W', W' = W) (hm : compMult L t W = 2)
    (hdeg : compDeg k f L hd2.le t ht W = 1) : False := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have := W.2.1
  have hgen : IsGenericPoint W.genericPt (W.1.support : Set X) :=
    Stacks.AlgebraicGeometry.CoherentDevissageGlue.isGenericPoint_subschemeι_genericPoint W.1
  have hne : Nonempty (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme := by
    have hmem := W.2.2.1 hgen.mem
    rw [Stacks.Chow.supp_pushforwardStructureSheaf] at hmem
    obtain ⟨z, -⟩ := hmem
    exact ⟨z⟩
  have hΘ := TDich3.topologicalKrullDim_theta_eq k f L hd2 t ht
  have hdimW : topologicalKrullDim W.1.subscheme = ((1 : ℕ) : WithBot ℕ∞) := by
    rw [W.2.2.2, topologicalKrullDim_supp_thetaSheaf]
    exact hΘ
  -- Leaf G2: `W` is an effective Cartier divisor; `N := 𝒪_X(W)`.
  have hW : Stacks.Divisors.IsEffectiveCartierDivisor W.1 :=
    TDichR4G2.isEffectiveCartierDivisor_curve f (hd2.trans (by norm_num)) W.1 hdimW
  set N : X.Modules := (Stacks.Divisors.invertibleSheaf W.1 : X.Modules) with hNdef
  have hN : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N :=
    Stacks.Divisors.isInvertible_invertibleSheaf W.1
  clear_value N
  -- `(L · N) = (N · Θ)`
  have h1 := pair_eq_theta k f L hd2.le t ht N
  -- `(N · Θ) = 2 (N · W)`
  have h2 := intersectionNumber_eq_sum_topDimComponents k f (Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι 1 hΘ
    (fun _ => N)
  rw [finsum_eq_single _ W (fun W' h => absurd (hall W') h)] at h2
  have hm' : Stacks.Chow.sheafMultiplicity
      ((Scheme.Modules.pushforward (Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι).obj
        (Stacks.Ample.unitModule (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme)) W.genericPt = 2 := hm
  rw [hm'] at h2
  -- `(L · N) = (N · L) = (L · W) = 1`
  have h3 := divisor_pair_eq k f hd2.le W.1 N (eqToIso hNdef) L
  have h4 := pair_symm k f L hd2.le N
  have h5 : intersectionNumber k f W.1.subschemeι 1
      (topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k f (𝟙 X) 1
        hd2.le W.1) (fun _ => L) = 1 := hdeg
  have key : (1 : ℤ) = 2 * _ := ((h5.symm.trans h3.symm).trans h4).trans (h1.trans h2)
  omega

end Generic

end RamanujanWeil.Arith.TDichR6G3

open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace RamanujanWeil.Arith.Deuring.Geom.G7.TDichR6G3

/-! ### Specialization to the level quotient -/

section Level

set_option linter.unusedSectionVars false

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil
  RamanujanWeil.Arith.Deuring.Geom.G7.LevelIface Stacks.Groupoids
  RamanujanWeil.Arith.Deuring.Geom.G7.TDichR4P3 RamanujanWeil.Arith.TDichR5G1
  RamanujanWeil.Arith.Deuring.Geom.G7.TDichR5G1 RamanujanWeil.Arith.TDichR6G3

variable {K : Type u} [Field K] [Fintype K] {W W' : WeierstrassCurve K} [W.IsElliptic]
  [W'.IsElliptic] {S : Jac.JacSite W} {S' : Jac.JacSite W'}

/-- **Leaf G3 for the level quotient.** For `B = (J × J')/Γ_n` with its level polarization `P`
and `0 ≠ t ∈ Γ(B, P.L)`, `Θ = Z(t)` is not a single component of multiplicity `2` and degree
`P.L · W = 1` (the middle disjunct of `theta_trichotomy_level` is impossible). -/
theorem not_double_level {ℓ : ℕ} (hℓ : ℓ.Prime)
    {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))}
    {hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)} {n : ℕ} {G : Glue (Γ ℓ v n)}
    (P : LevelPolarization S S' v hv n G) :
    letI := isInvertible_L P
    haveI := isIntegral_B G
    ∀ (t : Γ(P.L, ⊤)) (ht : t ≠ 0) (Wc : TopDimIntegralSubscheme (thetaSheaf P.L t)),
      (∀ W', W' = Wc) → compMult P.L t Wc = 2 →
      compDeg (AlgebraicClosure K) G.B.hom P.L (topologicalKrullDim_B' hℓ G).le t ht Wc = 1 →
      False := by
  letI := isInvertible_L P
  haveI := isIntegral_B G
  intro t ht Wc hall hm hdeg
  haveI : Smooth G.B.hom := smooth_of_isAbelianVariety (AlgebraicClosure K) G.B
  exact not_double (AlgebraicClosure K) G.B.hom P.L (topologicalKrullDim_B' hℓ G) t ht Wc hall
    hm hdeg

/-- **G1 + G3: the theta dichotomy for the level quotient.** The 1-dimensional components of
`Θ = Z(t)` are either a single one of multiplicity `1` and degree `2`, or two distinct ones of
multiplicity `1` and degree `1`. -/
theorem theta_dichotomy_level {ℓ : ℕ} (hℓ : ℓ.Prime) (hk : IsUnit (ℓ : AlgebraicClosure K))
    {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))}
    {hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)} {n : ℕ} {G : Glue (Γ ℓ v n)}
    (P : LevelPolarization S S' v hv n G) :
    letI := isInvertible_L P
    haveI := isIntegral_B G
    ∀ (t : Γ(P.L, ⊤)) (ht : t ≠ 0),
    (∃ W, (∀ W', W' = W) ∧ compMult P.L t W = 1 ∧
        compDeg (AlgebraicClosure K) G.B.hom P.L (topologicalKrullDim_B' hℓ G).le t ht W = 2) ∨
    (∃ W₁ W₂, W₁ ≠ W₂ ∧ (∀ W', W' = W₁ ∨ W' = W₂) ∧
      compMult P.L t W₁ = 1 ∧ compMult P.L t W₂ = 1 ∧
      compDeg (AlgebraicClosure K) G.B.hom P.L (topologicalKrullDim_B' hℓ G).le t ht W₁ = 1 ∧
      compDeg (AlgebraicClosure K) G.B.hom P.L (topologicalKrullDim_B' hℓ G).le t ht W₂ = 1) := by
  letI := isInvertible_L P
  haveI := isIntegral_B G
  intro t ht
  rcases theta_trichotomy_level hℓ hk P t ht with h | ⟨Wc, hall, hm, hdeg⟩ | h
  · exact Or.inl h
  · exact (not_double_level hℓ P t ht Wc hall hm hdeg).elim
  · exact Or.inr h

end Level

end RamanujanWeil.Arith.Deuring.Geom.G7.TDichR6G3

