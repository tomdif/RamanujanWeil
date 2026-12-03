import RamanujanWeil.Arith.TDichR6_G3
import RamanujanWeil.Arith.TDichR5_N3
import RamanujanWeil.Arith.TDichR5_A3full
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeUnits

/-!
# Leaf R1 (dichotomy): two components, `C_i² = 0` and `C₁ · C₂ = 1`

Let `X` be an integral surface, smooth and proper over a field `k`, `L` invertible and
`0 ≠ t ∈ Γ(X, L)`, `Θ := Z(t)`. Suppose the top-dimensional components of `Θ` are exactly two
distinct integral curves `W₁ ≠ W₂`, each of multiplicity `1` and degree `L · W_i = 1`. By leaf G2
each `W_i = Z(s_i)` for an invertible `M_i = 𝒪(W_i)`. Then, assuming self-intersections are
even (leaf A3) and `M_i · M_i ≥ 0` for integral curves (leaf N3):

* `1 = (L · W_i) = (M_i · L) = (L · M_i) = (M_i · Θ) = (M_i · W₁) + (M_i · W₂)`
  ([Stacks, Tags 0BEU, 0BES] and symmetry);
* `(M_i · W_i) = (M_i · M_i)` (Tag 0BEU along `W_i = Z(s_i)`), even and `≥ 0`;
* `(M_i · W_j) ≥ 0` for `j ≠ i` (leaf N3, since `W_j ⊄ W_i`);

hence `M_i · M_i = 0`, `M_i · W_j = 1` and `M₁ · M₂ = 1`.

`two_comp_numbers` is the generic statement (with the A3/N3 inputs as hypotheses);
`two_comp_numbers_level` discharges them on the level quotient `B = (J × J')/Γ_n` with its level
polarization, in exactly the form of the last disjunct of `TDichR6G3.theta_dichotomy_level`.
-/

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

namespace RamanujanWeil.Arith.TDichR7R1

open RamanujanWeil.Arith.TDichR5G1 RamanujanWeil.Arith.TDichR6G3

attribute [local instance] isCoherent_pushforward_of_isClosedImmersion
attribute [local instance] isInvertible_pair

/-- A finsum over a type with exactly two elements. -/
theorem finsum_two {α M : Type*} [AddCommMonoid M] (a b : α) (hab : a ≠ b)
    (hall : ∀ x, x = a ∨ x = b) (g : α → M) : ∑ᶠ x, g x = g a + g b := by
  classical
  rw [finsum_eq_sum_of_support_subset g (s := {a, b}) (by
    intro x _
    rcases hall x with rfl | rfl <;> simp)]
  exact Finset.sum_pair hab

/-- Intersection numbers along equal closed subschemes agree. -/
theorem int_congr_ideal (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsProper f] {E D : X.IdealSheafData} (h : E = D) (d : ℕ)
    (hE : topologicalKrullDim E.subscheme ≤ (d : WithBot ℕ∞))
    (hD : topologicalKrullDim D.subscheme ≤ (d : WithBot ℕ∞)) (N : Fin d → X.Modules)
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (N j)] :
    intersectionNumber k f E.subschemeι d hE N = intersectionNumber k f D.subschemeι d hD N := by
  subst h
  rfl

/-- Two distinct top-dimensional integral components are not contained in one another:
`¬ W₁ ≤ W₂` as ideal sheaves (i.e. `W₂ ⊄ W₁`). -/
theorem not_le_of_ne (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] {F : X.Modules} (W₁ W₂ : TopDimIntegralSubscheme F)
    (h : W₁ ≠ W₂) : ¬ W₁.1 ≤ W₂.1 := by
  intro hle
  have hsub : (W₂.1.support : Set X) ⊆ (W₁.1.support : Set X) :=
    fun x hx => Scheme.IdealSheafData.support_antitone hle hx
  have hZ := mem_irreducibleComponents_preimage_support k f F W₂
  have hW := mem_irreducibleComponents_preimage_support k f F W₁
  have heq := Set.Subset.antisymm (Set.preimage_mono hsub) (hZ.2 hW.1 (Set.preimage_mono hsub))
  apply h
  refine TopDimIntegralSubscheme.val_injective F ?_
  ext x
  exact ⟨fun hx ↦ (Set.ext_iff.mp heq ⟨x, W₁.2.2.1 hx⟩).mpr hx,
    fun hx ↦ (Set.ext_iff.mp heq ⟨x, W₂.2.2.1 hx⟩).mp hx⟩

section Generic

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  [IsIntegral X] (L : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

set_option maxHeartbeats 4000000 in
/-- **Core computation for one component.** With `Θ = W_i + W_j` (multiplicities `1`),
`L · W_i = 1` and `W_i = Z(s)` for `s ∈ Γ(X, M)`, `M` invertible, with `M · M` even and `≥ 0`:
`M · M = 0` and `M · W_j = 1`. -/
theorem comp_numbers [Smooth f] (hd2 : topologicalKrullDim X = ((1 + 1 : ℕ) : WithBot ℕ∞))
    (t : Γ(L, ⊤)) (ht : t ≠ 0) (Wi Wj : TopDimIntegralSubscheme (thetaSheaf L t))
    (hne : Wi ≠ Wj) (hall : ∀ W', W' = Wi ∨ W' = Wj)
    (hmi : compMult L t Wi = 1) (hmj : compMult L t Wj = 1)
    (hdeg : compDeg k f L hd2.le t ht Wi = 1)
    (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] (s : Γ(M, ⊤))
    (hs : Stacks.RegularSectionSequence.zeroScheme X M s = Wi.1)
    (heven : Even (intersectionNumber k f (𝟙 X) (1 + 1) hd2.le ![M, M]))
    (hnn : 0 ≤ intersectionNumber k f (𝟙 X) (1 + 1) hd2.le ![M, M]) :
    intersectionNumber k f (𝟙 X) (1 + 1) hd2.le ![M, M] = 0 ∧
    intersectionNumber k f Wj.1.subschemeι 1
      (topologicalKrullDim_comp_le k f L hd2.le t ht Wj) (fun _ => M) = 1 := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have := Wi.2.1
  have := Wj.2.1
  have hgen : IsGenericPoint Wi.genericPt (Wi.1.support : Set X) :=
    Stacks.AlgebraicGeometry.CoherentDevissageGlue.isGenericPoint_subschemeι_genericPoint Wi.1
  have hneΘ : Nonempty (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme := by
    have hmem := Wi.2.2.1 hgen.mem
    rw [Stacks.Chow.supp_pushforwardStructureSheaf] at hmem
    obtain ⟨z, -⟩ := hmem
    exact ⟨z⟩
  have hX : Nonempty X := ⟨Wi.genericPt⟩
  have hΘ := TDich3.topologicalKrullDim_theta_eq k f L hd2 t ht
  have hdimi : topologicalKrullDim Wi.1.subscheme = ((1 : ℕ) : WithBot ℕ∞) := by
    rw [Wi.2.2.2, topologicalKrullDim_supp_thetaSheaf]
    exact hΘ
  -- `W_i` is effective Cartier (leaf G2), so `s ≠ 0`.
  have hWi : Stacks.Divisors.IsEffectiveCartierDivisor Wi.1 :=
    TDichR4G2.isEffectiveCartierDivisor_curve f (hd2.trans (by norm_num)) Wi.1 hdimi
  have hs0 : s ≠ 0 := by
    refine Stacks.Divisors.ne_zero_of_isEffectiveCartierDivisor_zeroScheme M s ?_
    have hs' : Stacks.Divisors.zeroScheme X M s = Wi.1 := hs
    rw [hs']
    exact hWi
  -- `(M · L) = (L · Z(s)) = (L · W_i) = 1`
  have e1 := pair_eq_theta k f M hd2.le s hs0 L
  have e1' := int_congr_ideal k f hs 1
    (TDich3.topologicalKrullDim_theta_le k f M hd2.le s hs0)
    (topologicalKrullDim_comp_le k f L hd2.le t ht Wi) (fun _ => L)
  have h5 : intersectionNumber k f Wi.1.subschemeι 1
      (topologicalKrullDim_comp_le k f L hd2.le t ht Wi) (fun _ => L) = 1 := hdeg
  -- `(M · L) = (L · M)`
  have e2 := pair_symm k f L hd2.le M
  -- `(L · M) = (M · Θ) = (M · W_i) + (M · W_j)`
  have e3 := pair_eq_theta k f L hd2.le t ht M
  have e4 := intersectionNumber_eq_sum_topDimComponents k f
    (Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι 1 hΘ (fun _ => M)
  rw [finsum_two Wi Wj hne hall] at e4
  have hmi' : Stacks.Chow.sheafMultiplicity
      ((Scheme.Modules.pushforward (Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι).obj
        (Stacks.Ample.unitModule (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme))
        Wi.genericPt = 1 := hmi
  have hmj' : Stacks.Chow.sheafMultiplicity
      ((Scheme.Modules.pushforward (Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι).obj
        (Stacks.Ample.unitModule (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme))
        Wj.genericPt = 1 := hmj
  rw [hmi', hmj', one_mul, one_mul] at e4
  -- `(M · M) = (M · Z(s)) = (M · W_i)`
  have e5 := pair_eq_theta k f M hd2.le s hs0 M
  have e5' := int_congr_ideal k f hs 1
    (TDich3.topologicalKrullDim_theta_le k f M hd2.le s hs0)
    (topologicalKrullDim_comp_le k f L hd2.le t ht Wi) (fun _ => M)
  -- `(M · W_j) ≥ 0` (leaf N3)
  have hCD : ¬ Stacks.RegularSectionSequence.zeroScheme X M s ≤ Wj.1 := by
    rw [hs]
    exact not_le_of_ne k f Wi Wj hne
  have e6 := (TDichR5N3.curve_int_nonneg k f M s Wj.1
    (topologicalKrullDim_comp_le k f L hd2.le t ht Wj) hCD).1
  have hfam : (![M] : Fin 1 → X.Modules) = fun _ => M := by
    funext j; fin_cases j; rfl
  have e6' := intersectionNumber_congr_family k f Wj.1.subschemeι 1
    (topologicalKrullDim_comp_le k f L hd2.le t ht Wj) hfam
  rw [e6'] at e6
  -- assemble
  set a := intersectionNumber k f (𝟙 X) (1 + 1) hd2.le ![M, M] with ha
  set c := intersectionNumber k f Wj.1.subschemeι 1
      (topologicalKrullDim_comp_le k f L hd2.le t ht Wj) (fun _ => M) with hc
  have hsum : (1 : ℤ) = a + c := by
    have h1 : intersectionNumber k f (𝟙 X) (1 + 1) hd2.le ![M, L] = 1 :=
      (e1.trans e1').trans h5
    have h2 : intersectionNumber k f (𝟙 X) (1 + 1) hd2.le ![M, L] =
        intersectionNumber k f Wi.1.subschemeι 1
          (topologicalKrullDim_comp_le k f L hd2.le t ht Wi) (fun _ => M) + c :=
      (e2.trans e3).trans e4
    have h3 : a = intersectionNumber k f Wi.1.subschemeι 1
        (topologicalKrullDim_comp_le k f L hd2.le t ht Wi) (fun _ => M) := e5.trans e5'
    rw [← h1, h2, h3]
  obtain ⟨r, hr⟩ := heven
  refine ⟨?_, ?_⟩ <;> omega

set_option maxHeartbeats 4000000 in
/-- **Leaf R1 (generic form).** On an integral surface `X`, smooth and proper over `k`, with
`L` invertible and `0 ≠ t ∈ Γ(X, L)`, suppose `Θ = Z(t)` has exactly two distinct
top-dimensional components `W₁ ≠ W₂`, both of multiplicity `1` and degree `L · W_i = 1`. Assume
self-intersections of invertible sheaves are even (leaf A3) and `M · M ≥ 0` whenever `Z(s)` is an
integral curve for some `s ∈ Γ(X, M)` (leaf N3). Then `W_i = Z(s_i)` for invertible `M_i`
(leaf G2) with `M₁ · M₁ = 0`, `M₂ · M₂ = 0`, `M₁ · W₂ = 1`, `M₂ · W₁ = 1` and `M₁ · M₂ = 1`. -/
theorem two_comp_numbers [Smooth f] (hd2 : topologicalKrullDim X = ((1 + 1 : ℕ) : WithBot ℕ∞))
    (heven : ∀ (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M],
      Even (intersectionNumber k f (𝟙 X) (1 + 1) hd2.le ![M, M]))
    (hnn : ∀ (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
      (s : Γ(M, ⊤)), IsIntegral (Stacks.RegularSectionSequence.zeroScheme X M s).subscheme →
      topologicalKrullDim (Stacks.RegularSectionSequence.zeroScheme X M s).subscheme =
        ((1 : ℕ) : WithBot ℕ∞) →
      0 ≤ intersectionNumber k f (𝟙 X) (1 + 1) hd2.le ![M, M])
    (t : Γ(L, ⊤)) (ht : t ≠ 0) (W₁ W₂ : TopDimIntegralSubscheme (thetaSheaf L t))
    (hne : W₁ ≠ W₂) (hall : ∀ W', W' = W₁ ∨ W' = W₂)
    (hm₁ : compMult L t W₁ = 1) (hm₂ : compMult L t W₂ = 1)
    (hdeg₁ : compDeg k f L hd2.le t ht W₁ = 1) (hdeg₂ : compDeg k f L hd2.le t ht W₂ = 1) :
    ∃ (M₁ : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M₁)
      (s₁ : Γ(M₁, ⊤)) (M₂ : X.Modules)
      (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M₂) (s₂ : Γ(M₂, ⊤)),
      Stacks.RegularSectionSequence.zeroScheme X M₁ s₁ = W₁.1 ∧
      Stacks.RegularSectionSequence.zeroScheme X M₂ s₂ = W₂.1 ∧
      intersectionNumber k f (𝟙 X) (1 + 1) hd2.le ![M₁, M₁] = 0 ∧
      intersectionNumber k f (𝟙 X) (1 + 1) hd2.le ![M₂, M₂] = 0 ∧
      intersectionNumber k f W₂.1.subschemeι 1
        (topologicalKrullDim_comp_le k f L hd2.le t ht W₂) (fun _ => M₁) = 1 ∧
      intersectionNumber k f W₁.1.subschemeι 1
        (topologicalKrullDim_comp_le k f L hd2.le t ht W₁) (fun _ => M₂) = 1 ∧
      intersectionNumber k f (𝟙 X) (1 + 1) hd2.le ![M₁, M₂] = 1 := by
  have := W₁.2.1
  have := W₂.2.1
  have hgen : IsGenericPoint W₁.genericPt (W₁.1.support : Set X) :=
    Stacks.AlgebraicGeometry.CoherentDevissageGlue.isGenericPoint_subschemeι_genericPoint W₁.1
  have hneΘ : Nonempty (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme := by
    have hmem := W₁.2.2.1 hgen.mem
    rw [Stacks.Chow.supp_pushforwardStructureSheaf] at hmem
    obtain ⟨z, -⟩ := hmem
    exact ⟨z⟩
  have hΘ := TDich3.topologicalKrullDim_theta_eq k f L hd2 t ht
  have hdim : ∀ W : TopDimIntegralSubscheme (thetaSheaf L t),
      topologicalKrullDim W.1.subscheme = ((1 : ℕ) : WithBot ℕ∞) := by
    intro W
    rw [W.2.2.2, topologicalKrullDim_supp_thetaSheaf]
    exact hΘ
  have hX2 : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞) := hd2.trans (by norm_num)
  obtain ⟨M₁, hM₁, s₁, hs₁⟩ := TDichR4G2.curve_cartier f hX2 W₁.1 (hdim W₁)
  obtain ⟨M₂, hM₂, s₂, hs₂⟩ := TDichR4G2.curve_cartier f hX2 W₂.1 (hdim W₂)
  have hnn₁ := hnn M₁ s₁ (by rw [hs₁]; infer_instance) (by rw [hs₁]; exact hdim W₁)
  have hnn₂ := hnn M₂ s₂ (by rw [hs₂]; infer_instance) (by rw [hs₂]; exact hdim W₂)
  obtain ⟨h11, h12⟩ := comp_numbers k f L hd2 t ht W₁ W₂ hne hall hm₁ hm₂ hdeg₁ M₁ s₁ hs₁
    (heven M₁) hnn₁
  obtain ⟨h22, h21⟩ := comp_numbers k f L hd2 t ht W₂ W₁ hne.symm
    (fun W' => (hall W').symm) hm₂ hm₁ hdeg₂ M₂ s₂ hs₂ (heven M₂) hnn₂
  -- `(M₁ · M₂) = (M₂ · Z(s₁)) = (M₂ · W₁) = 1`
  have hX : Nonempty X := ⟨W₁.genericPt⟩
  have hs0 : s₁ ≠ 0 := by
    refine Stacks.Divisors.ne_zero_of_isEffectiveCartierDivisor_zeroScheme M₁ s₁ ?_
    have hs' : Stacks.Divisors.zeroScheme X M₁ s₁ = W₁.1 := hs₁
    rw [hs']
    exact TDichR4G2.isEffectiveCartierDivisor_curve f hX2 W₁.1 (hdim W₁)
  have e := pair_eq_theta k f M₁ hd2.le s₁ hs0 M₂
  have e' := int_congr_ideal k f hs₁ 1
    (TDich3.topologicalKrullDim_theta_le k f M₁ hd2.le s₁ hs0)
    (topologicalKrullDim_comp_le k f L hd2.le t ht W₁) (fun _ => M₂)
  exact ⟨M₁, hM₁, s₁, M₂, hM₂, s₂, hs₁, hs₂, h11, h22, h12, h21, (e.trans e').trans h21⟩

end Generic

end RamanujanWeil.Arith.TDichR7R1

open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace RamanujanWeil.Arith.Deuring.Geom.G7.TDichR7R1

/-! ### Specialization to the level quotient -/

section Level

set_option linter.unusedSectionVars false

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil
  RamanujanWeil.Arith.Deuring.Geom.G7.LevelIface Stacks.Groupoids
  RamanujanWeil.Arith.Deuring.Geom.G7.TDichR4P3 RamanujanWeil.Arith.TDichR5G1
  RamanujanWeil.Arith.Deuring.Geom.G7.TDichR5G1 RamanujanWeil.Arith.TDichR7R1

variable {K : Type u} [Field K] [Fintype K] {W W' : WeierstrassCurve K} [W.IsElliptic]
  [W'.IsElliptic] {S : Jac.JacSite W} {S' : Jac.JacSite W'}

set_option maxHeartbeats 4000000 in
/-- **Leaf R1 for the level quotient.** For `B = (J × J')/Γ_n` with its level polarization `P`
and `0 ≠ t ∈ Γ(B, P.L)`, if `Θ = Z(t)` has exactly two distinct components `W₁ ≠ W₂`, each of
multiplicity `1` and degree `P.L · W_i = 1`, then `W_i = Z(s_i)` for invertible `M_i = 𝒪(W_i)`
with `M₁² = M₂² = 0`, `M₁ · W₂ = M₂ · W₁ = 1` and `M₁ · M₂ = 1`. -/
theorem two_comp_numbers_level {ℓ : ℕ} (hℓ : ℓ.Prime)
    {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))}
    {hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)} {n : ℕ} {G : Glue (Γ ℓ v n)}
    (P : LevelPolarization S S' v hv n G) :
    letI := isInvertible_L P
    haveI := isIntegral_B G
    ∀ (t : Γ(P.L, ⊤)) (ht : t ≠ 0) (W₁ W₂ : TopDimIntegralSubscheme (thetaSheaf P.L t)),
      W₁ ≠ W₂ → (∀ W', W' = W₁ ∨ W' = W₂) →
      compMult P.L t W₁ = 1 → compMult P.L t W₂ = 1 →
      compDeg (AlgebraicClosure K) G.B.hom P.L (topologicalKrullDim_B' hℓ G).le t ht W₁ = 1 →
      compDeg (AlgebraicClosure K) G.B.hom P.L (topologicalKrullDim_B' hℓ G).le t ht W₂ = 1 →
      ∃ (M₁ : G.B.left.Modules)
        (_ : SheafOfModules.IsInvertible G.B.left.presheaf G.B.left.ringCatSheaf.2 M₁)
        (s₁ : Γ(M₁, ⊤)) (M₂ : G.B.left.Modules)
        (_ : SheafOfModules.IsInvertible G.B.left.presheaf G.B.left.ringCatSheaf.2 M₂)
        (s₂ : Γ(M₂, ⊤)),
        Stacks.RegularSectionSequence.zeroScheme G.B.left M₁ s₁ = W₁.1 ∧
        Stacks.RegularSectionSequence.zeroScheme G.B.left M₂ s₂ = W₂.1 ∧
        intersectionNumber (AlgebraicClosure K) G.B.hom (𝟙 _) (1 + 1)
          (topologicalKrullDim_B' hℓ G).le ![M₁, M₁] = 0 ∧
        intersectionNumber (AlgebraicClosure K) G.B.hom (𝟙 _) (1 + 1)
          (topologicalKrullDim_B' hℓ G).le ![M₂, M₂] = 0 ∧
        intersectionNumber (AlgebraicClosure K) G.B.hom W₂.1.subschemeι 1
          (topologicalKrullDim_comp_le (AlgebraicClosure K) G.B.hom P.L
            (topologicalKrullDim_B' hℓ G).le t ht W₂) (fun _ => M₁) = 1 ∧
        intersectionNumber (AlgebraicClosure K) G.B.hom W₁.1.subschemeι 1
          (topologicalKrullDim_comp_le (AlgebraicClosure K) G.B.hom P.L
            (topologicalKrullDim_B' hℓ G).le t ht W₁) (fun _ => M₂) = 1 ∧
        intersectionNumber (AlgebraicClosure K) G.B.hom (𝟙 _) (1 + 1)
          (topologicalKrullDim_B' hℓ G).le ![M₁, M₂] = 1 := by
  letI := isInvertible_L P
  haveI := isIntegral_B G
  intro t ht W₁ W₂ hne hall hm₁ hm₂ hdeg₁ hdeg₂
  haveI : Smooth G.B.hom := smooth_of_isAbelianVariety (AlgebraicClosure K) G.B
  have h2 := abDim_B hℓ G
  have hd : topologicalKrullDim G.B.left ≤ ((2 : ℕ) : WithBot ℕ∞) :=
    (topologicalKrullDim_B hℓ G).le
  refine two_comp_numbers (AlgebraicClosure K) G.B.hom P.L (topologicalKrullDim_B' hℓ G)
    (fun M _ => TDichR5.even_selfIntersection' G.B h2 hd M)
    (fun M _ s hint hdim => @TDichR5N3.selfInt_nonneg _ _ _ G.B _ _ h2 hd M _ s hint hdim)
    t ht W₁ W₂ hne hall hm₁ hm₂ hdeg₁ hdeg₂

end Level

end RamanujanWeil.Arith.Deuring.Geom.G7.TDichR7R1

