import RamanujanWeil.Arith.TDich3_A5
import RamanujanWeil.Arith.TDichR4_P3
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Components
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity
import StacksFrontier.AlgebraicGeometry.Chow.CoherentCycle.Multiplicity
import StacksFrontier.AlgebraicGeometry.Chow.CoherentCycle.ClosedSubscheme
import StacksFrontier.AlgebraicGeometry.CoherentDevissageGlue.Basic
import StacksFrontier.AlgebraicGeometry.CurveEulerBridge.Basic
import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

/-!
# Leaf G1 (dichotomy): the component trichotomy for `Θ = Z(t)`

Let `X` be an integral surface, proper over a field `k`, `L` an ample invertible `𝒪_X`-module
with `(L · L) = 2`, and `0 ≠ t ∈ Γ(X, L)`, `Θ := Z(t)`. Writing `W` for the top-dimensional
(= 1-dimensional) integral components of `Θ` (the index type `TopDimIntegralSubscheme (Θ_*𝒪_Θ)`
of [Stacks, Tag 0BES]), `m_W` for their multiplicities and `L · W` for their degrees, exactly one
of the following holds:

* `Θ` has a single component `W`, `m_W = 1`, `L · W = 2`;
* `Θ` has a single component `W`, `m_W = 2`, `L · W = 1`;
* `Θ` has exactly two components `W₁ ≠ W₂`, both of multiplicity `1` and degree `1`.

Proof: `2 = L · L = L · Θ` (A5, Tag 0BEU) `= ∑_W m_W (L · W)` (Tag 0BES), with `m_W ≥ 1`
(Tag 02QW: finite length at generic points) and `L · W ≥ 1` (Tag 0BEV, `L` ample).

The generic statement is `theta_trichotomy`; `theta_trichotomy_level` specializes it to the level
quotient `B = (J × J')/Γ_n` with its level polarization, using P3 (`L · L = 2`).
-/

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

namespace RamanujanWeil.Arith.TDichR5G1

attribute [local instance] isCoherent_pushforward_of_isClosedImmersion

section Generic

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  [IsIntegral X] (L : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

/-- The sheaf `Θ_*𝒪_Θ` on `X` whose top-dimensional components are those of `Θ = Z(t)`. -/
abbrev thetaSheaf (t : Γ(L, ⊤)) : X.Modules :=
  (Scheme.Modules.pushforward (Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι).obj
    (Stacks.Ample.unitModule (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme)

omit [IsIntegral X] in
/-- The support of `Θ_*𝒪_Θ` has the dimension of `Θ`. -/
theorem topologicalKrullDim_supp_thetaSheaf (t : Γ(L, ⊤)) :
    topologicalKrullDim (_root_.SheafOfModules.supp (thetaSheaf L t)) =
      topologicalKrullDim (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme := by
  rw [Stacks.Chow.supp_pushforwardStructureSheaf, topologicalKrullDim_range_eq]

include f in
/-- A component of `Θ` has dimension `≤ 1`. -/
theorem topologicalKrullDim_comp_le (hd : topologicalKrullDim X ≤ ((1 + 1 : ℕ) : WithBot ℕ∞))
    (t : Γ(L, ⊤)) (ht : t ≠ 0) (W : TopDimIntegralSubscheme (thetaSheaf L t)) :
    topologicalKrullDim W.1.subscheme ≤ ((1 : ℕ) : WithBot ℕ∞) := by
  rw [W.2.2.2, topologicalKrullDim_supp_thetaSheaf]
  exact TDich3.topologicalKrullDim_theta_le k f L hd t ht

/-- The degree `L · W` of a component `W` of `Θ`. -/
def compDeg (hd : topologicalKrullDim X ≤ ((1 + 1 : ℕ) : WithBot ℕ∞)) (t : Γ(L, ⊤)) (ht : t ≠ 0)
    (W : TopDimIntegralSubscheme (thetaSheaf L t)) : ℤ :=
  intersectionNumber k f W.1.subschemeι 1 (topologicalKrullDim_comp_le k f L hd t ht W)
    (fun _ => L)

/-- The multiplicity `m_W` of `Θ` along a component `W`. -/
abbrev compMult (t : Γ(L, ⊤)) (W : TopDimIntegralSubscheme (thetaSheaf L t)) : ℤ :=
  Stacks.Chow.sheafMultiplicity (thetaSheaf L t) W.genericPt

omit [IsIntegral X] [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] in
include f in
/-- `m_W ≥ 1`. -/
theorem compMult_pos (t : Γ(L, ⊤)) (W : TopDimIntegralSubscheme (thetaSheaf L t)) :
    0 < compMult L t W := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : (Stacks.Ample.unitModule (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k ((Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι ≫ f)
  have := W.2.1
  have hgen : IsGenericPoint W.genericPt (W.1.support : Set X) :=
    Stacks.AlgebraicGeometry.CoherentDevissageGlue.isGenericPoint_subschemeι_genericPoint W.1
  have hsub : (W.1.support : Set X) ⊆ _root_.SheafOfModules.supp (thetaSheaf L t) := W.2.2.1
  have hC := mem_irreducibleComponents_preimage_support k f (thetaSheaf L t) W
  have : (thetaSheaf L t).IsCoherent := isCoherent_pushforward_of_isClosedImmersion _ _
  refine Stacks.Chow.sheafMultiplicity_pos_of_mem_supp _ ?_ (hsub hgen.mem)
  refine Stacks.Chow.isFiniteLength_stalk_of_isGenericPoint_component_supp (thetaSheaf L t)
    ⟨_, hC⟩ W.genericPt ?_
  have himg : (Subtype.val : _root_.SheafOfModules.supp (thetaSheaf L t) → X) ''
      (Subtype.val ⁻¹' (W.1.support : Set X)) = (W.1.support : Set X) := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype]
    exact Set.inter_eq_left.mpr hsub
  simpa only [himg] using hgen

include f in
/-- `L · W ≥ 1` for `L` ample ([Stacks, Tag 0BEV]). -/
theorem compDeg_pos (hd2 : topologicalKrullDim X = ((1 + 1 : ℕ) : WithBot ℕ∞))
    (hamp : Scheme.Modules.IsAmple X L) (t : Γ(L, ⊤)) (ht : t ≠ 0)
    (W : TopDimIntegralSubscheme (thetaSheaf L t)) :
    0 < compDeg k f L hd2.le t ht W := by
  have hdimW : topologicalKrullDim W.1.subscheme = ((1 : ℕ) : WithBot ℕ∞) := by
    rw [W.2.2.2, topologicalKrullDim_supp_thetaSheaf]
    by_cases hne : Nonempty (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme
    · exact TDich3.topologicalKrullDim_theta_eq k f L hd2 t ht
    · -- an empty `Θ` has no components
      exfalso
      have : IsEmpty (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme := not_nonempty_iff.mp hne
      have := W.2.1
      have hgen : IsGenericPoint W.genericPt (W.1.support : Set X) :=
        Stacks.AlgebraicGeometry.CoherentDevissageGlue.isGenericPoint_subschemeι_genericPoint W.1
      have hmem := W.2.2.1 hgen.mem
      rw [Stacks.Chow.supp_pushforwardStructureSheaf] at hmem
      obtain ⟨z, -⟩ := hmem
      exact IsEmpty.false z
  exact intersectionNumber_pos k f W.1.subschemeι 1 hdimW (fun _ => L) fun _ => hamp

end Generic

/-! ### The arithmetic: positive solutions of `∑ m_W d_W = 2` -/

theorem trichotomy_of_sum {ι : Type*} [Finite ι] (m d : ι → ℤ) (hm : ∀ i, 0 < m i)
    (hd : ∀ i, 0 < d i) (h : ∑ᶠ i, m i * d i = 2) :
    (∃ W, (∀ W', W' = W) ∧ m W = 1 ∧ d W = 2) ∨
    (∃ W, (∀ W', W' = W) ∧ m W = 2 ∧ d W = 1) ∨
    (∃ W₁ W₂, W₁ ≠ W₂ ∧ (∀ W', W' = W₁ ∨ W' = W₂) ∧
      m W₁ = 1 ∧ m W₂ = 1 ∧ d W₁ = 1 ∧ d W₂ = 1) := by
  classical
  haveI := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype] at h
  have hpos : ∀ i, 1 ≤ m i * d i := fun i => mul_pos (hm i) (hd i)
  have hcard : ((Finset.univ : Finset ι).card : ℤ) ≤ 2 := by
    have := Finset.card_nsmul_le_sum (Finset.univ : Finset ι) (fun i => m i * d i) 1
      (fun i _ => hpos i)
    rw [h] at this
    simpa using this
  have hc : (Finset.univ : Finset ι).card = 0 ∨ (Finset.univ : Finset ι).card = 1 ∨
      (Finset.univ : Finset ι).card = 2 := by omega
  rcases hc with hc | hc | hc
  · rw [Finset.card_eq_zero] at hc
    rw [hc, Finset.sum_empty] at h
    exact absurd h (by norm_num)
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
    have hall : ∀ W', W' = x := fun W' => by
      simpa [hx] using Finset.mem_univ W'
    rw [hx, Finset.sum_singleton] at h
    have h1 := hm x
    have h2 := hd x
    have hmle : m x ≤ 2 := by nlinarith
    have hmx : m x = 1 ∨ m x = 2 := by omega
    rcases hmx with hmx | hmx
    · rw [hmx, one_mul] at h
      exact Or.inl ⟨x, hall, hmx, h⟩
    · rw [hmx] at h
      exact Or.inr (Or.inl ⟨x, hall, hmx, by omega⟩)
  · obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp hc
    have hall : ∀ W', W' = x ∨ W' = y := fun W' => by
      simpa [hs] using Finset.mem_univ W'
    rw [hs, Finset.sum_pair hxy] at h
    have hx1 : m x * d x = 1 := by linarith [hpos x, hpos y]
    have hy1 : m y * d y = 1 := by linarith [hpos x, hpos y]
    have hmx : m x = 1 := Int.eq_one_of_mul_eq_one_right (hm x).le hx1
    have hdx : d x = 1 := Int.eq_one_of_mul_eq_one_left (hd x).le hx1
    have hmy : m y = 1 := Int.eq_one_of_mul_eq_one_right (hm y).le hy1
    have hdy : d y = 1 := Int.eq_one_of_mul_eq_one_left (hd y).le hy1
    exact Or.inr (Or.inr ⟨x, y, hxy, hall, hmx, hmy, hdx, hdy⟩)

section Generic2

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  [IsIntegral X] (L : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

/-- `L · Θ = ∑_W m_W (L · W) = L · L`. -/
theorem sum_compMult_compDeg (hd2 : topologicalKrullDim X = ((1 + 1 : ℕ) : WithBot ℕ∞))
    (t : Γ(L, ⊤)) (ht : t ≠ 0)
    (hLL : intersectionNumber k f (𝟙 X) (1 + 1) hd2.le (fun _ => L) ≠ 0) :
    ∑ᶠ W, compMult L t W * compDeg k f L hd2.le t ht W =
      intersectionNumber k f (𝟙 X) (1 + 1) hd2.le (fun _ => L) := by
  haveI := TDich3.nonempty_theta_of_selfIntersection_ne_zero k f L hd2.le t ht hLL
  have hΘ := TDich3.topologicalKrullDim_theta_eq k f L hd2 t ht
  have hsum := intersectionNumber_eq_sum_topDimComponents k f (Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι 1 hΘ
    (fun _ => L)
  have hA5 := TDich3.selfIntersection_eq_theta k f L hd2.le t ht
  exact (hA5.trans hsum).symm

/-- **Leaf G1 (generic form): component trichotomy for `Θ = Z(t)`.** On an integral surface
`X` proper over `k`, with `L` ample invertible, `(L · L) = 2` and `0 ≠ t ∈ Γ(X, L)`, the
top-dimensional integral components `W` of `Θ = Z(t)` (with multiplicities
`m_W = length 𝒪_{Θ,ξ_W}` and degrees `L · W`) are: one component with `m = 1, L · W = 2`; or
one component with `m = 2, L · W = 1`; or two distinct components with `m = 1, L · W = 1`. -/
theorem theta_trichotomy (hd2 : topologicalKrullDim X = ((1 + 1 : ℕ) : WithBot ℕ∞))
    (hamp : Scheme.Modules.IsAmple X L)
    (hLL : intersectionNumber k f (𝟙 X) (1 + 1) hd2.le (fun _ => L) = 2)
    (t : Γ(L, ⊤)) (ht : t ≠ 0) :
    (∃ W, (∀ W', W' = W) ∧ compMult L t W = 1 ∧ compDeg k f L hd2.le t ht W = 2) ∨
    (∃ W, (∀ W', W' = W) ∧ compMult L t W = 2 ∧ compDeg k f L hd2.le t ht W = 1) ∨
    (∃ W₁ W₂, W₁ ≠ W₂ ∧ (∀ W', W' = W₁ ∨ W' = W₂) ∧
      compMult L t W₁ = 1 ∧ compMult L t W₂ = 1 ∧
      compDeg k f L hd2.le t ht W₁ = 1 ∧ compDeg k f L hd2.le t ht W₂ = 1) := by
  have hne : intersectionNumber k f (𝟙 X) (1 + 1) hd2.le (fun _ => L) ≠ 0 := by
    rw [hLL]; norm_num
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := ⟨⟩
  have : Finite (TopDimIntegralSubscheme (thetaSheaf L t)) :=
    finite_topDimIntegralSubscheme k f _
  refine trichotomy_of_sum (compMult L t) (compDeg k f L hd2.le t ht)
    (compMult_pos k f L t) (compDeg_pos k f L hd2 hamp t ht) ?_
  rw [sum_compMult_compDeg k f L hd2 t ht hne, hLL]

end Generic2

end RamanujanWeil.Arith.TDichR5G1

open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace RamanujanWeil.Arith.Deuring.Geom.G7.TDichR5G1

/-! ### Specialization to the level quotient -/

section Level

set_option linter.unusedSectionVars false

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil
  RamanujanWeil.Arith.Deuring.Geom.G7.LevelIface Stacks.Groupoids
  RamanujanWeil.Arith.Deuring.Geom.G7.TDichR4P3 RamanujanWeil.Arith.TDichR5G1

variable {K : Type u} [Field K] [Fintype K] {W W' : WeierstrassCurve K} [W.IsElliptic]
  [W'.IsElliptic] {S : Jac.JacSite W} {S' : Jac.JacSite W'}

/-- `![M, M]` and `fun _ => M` have the same self-intersection. -/
theorem selfInt_vec (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [IsProper p] (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞)) (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] :
    intersectionNumber k p (𝟙 X) 2 hd ![M, M] = intersectionNumber k p (𝟙 X) 2 hd (fun _ => M) :=
  intersectionNumber_eq_of_forall_iso k p (𝟙 X) 2 hd _ _ (fun q => by
    fin_cases q
    · exact ⟨Iso.refl _⟩
    · exact ⟨Iso.refl _⟩)

theorem isIntegral_B {ℓ : ℕ} {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))}
    {n : ℕ} (G : Glue (Γ ℓ v n)) : AlgebraicGeometry.IsIntegral G.B.left :=
  GeometricallyIntegral.isIntegral_of_subsingleton G.B.hom

theorem topologicalKrullDim_B' {ℓ : ℕ} (hℓ : ℓ.Prime)
    {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))} {n : ℕ} (G : Glue (Γ ℓ v n)) :
    topologicalKrullDim G.B.left = ((1 + 1 : ℕ) : WithBot ℕ∞) := by
  rw [topologicalKrullDim_B hℓ G]

theorem isAmple_L {ℓ : ℕ}
    {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))}
    {hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)} {n : ℕ} {G : Glue (Γ ℓ v n)}
    (P : LevelPolarization S S' v hv n G) :
    letI := isInvertible_L P
    Scheme.Modules.IsAmple G.B.left P.L := by
  haveI := P.inv
  exact (Stacks.AmpleBridge.isAmple_iff_isAmple G.B.left P.L).mp P.amp

/-- **Leaf G1 for the level quotient.** For `B = (J × J')/Γ_n` with its level polarization `P`
and `0 ≠ t ∈ Γ(B, P.L)`, the 1-dimensional components of `Θ = Z(t)` are: one of multiplicity
`1` and degree `2`; or one of multiplicity `2` and degree `1`; or two distinct ones of
multiplicity `1` and degree `1` (degrees `P.L · W`). -/
theorem theta_trichotomy_level {ℓ : ℕ} (hℓ : ℓ.Prime) (hk : IsUnit (ℓ : AlgebraicClosure K))
    {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))}
    {hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)} {n : ℕ} {G : Glue (Γ ℓ v n)}
    (P : LevelPolarization S S' v hv n G) :
    letI := isInvertible_L P
    haveI := isIntegral_B G
    ∀ (t : Γ(P.L, ⊤)) (ht : t ≠ 0),
    (∃ W, (∀ W', W' = W) ∧ compMult P.L t W = 1 ∧
        compDeg (AlgebraicClosure K) G.B.hom P.L (topologicalKrullDim_B' hℓ G).le t ht W = 2) ∨
    (∃ W, (∀ W', W' = W) ∧ compMult P.L t W = 2 ∧
        compDeg (AlgebraicClosure K) G.B.hom P.L (topologicalKrullDim_B' hℓ G).le t ht W = 1) ∨
    (∃ W₁ W₂, W₁ ≠ W₂ ∧ (∀ W', W' = W₁ ∨ W' = W₂) ∧
      compMult P.L t W₁ = 1 ∧ compMult P.L t W₂ = 1 ∧
      compDeg (AlgebraicClosure K) G.B.hom P.L (topologicalKrullDim_B' hℓ G).le t ht W₁ = 1 ∧
      compDeg (AlgebraicClosure K) G.B.hom P.L (topologicalKrullDim_B' hℓ G).le t ht W₂ = 1) := by
  letI := isInvertible_L P
  haveI := isIntegral_B G
  intro t ht
  have hLL : intersectionNumber (AlgebraicClosure K) G.B.hom (𝟙 _) (1 + 1)
      (topologicalKrullDim_B' hℓ G).le (fun _ => P.L) = 2 :=
    (selfInt_vec _ _ _ P.L).symm.trans (L_sq_eq_two hℓ hk P)
  exact theta_trichotomy (AlgebraicClosure K) G.B.hom P.L (topologicalKrullDim_B' hℓ G)
    (isAmple_L P) hLL t ht

end Level

end RamanujanWeil.Arith.Deuring.Geom.G7.TDichR5G1
