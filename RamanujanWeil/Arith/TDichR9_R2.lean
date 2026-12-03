import RamanujanWeil.Arith.TDichR7_R1
import RamanujanWeil.Arith.TDichR8_H5
import RamanujanWeil.Arith.TDichR4_H3
import RamanujanWeil.Arith.TDichR3_H4
import StacksFrontier.AlgebraicGeometry.Curves.ModelNormalization
import StacksFrontier.AlgebraicGeometry.Curves.FunctionFieldCategories
import StacksFrontier.AlgebraicGeometry.Picard.AbelMapSurjective
import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.MultiplePointLength

/-!
# Leaf R2 (dichotomy): each component is a smooth genus-one curve, an elliptic subgroup up to
translation

Let `B` be an abelian surface over `k = k̄`, `M` invertible with `s ∈ Γ(B, M)` whose zero scheme
`Z = Z(s)` is an integral curve (dimension `1`), and `M · M = 0`. Then

* `genus Z = 1`: leaf A4/H1 gives `2 g(Z) = 2 + M·M = 2`;
* `Z` is smooth over `k`: the normalization `Z^ν` has genus `≤ g(Z) = 1` ([Stacks, Tag 0CE4],
  leaf H5); it is a smooth proper curve, so if its genus were `0`, the map `Z^ν → Z ⊂ B` would be
  constant (leaf H3, stated here as the hypothesis `hP1` in the generic form), and since
  `Z^ν → Z` is surjective `Z` would be a point, contradicting `dim Z = 1`. So `g(Z^ν) = g(Z)` and
  the equality case of Tag 0CE4 makes `Z` smooth;
* `Z` has a rational point, and for every rational point `σ` leaf H4 makes
  `Z ⊂ B`, translated by `-σ`, the image of a homomorphism from an elliptic curve.

`comp_elliptic` is the generic form (the "genus-0 curves in `B` are constant" input is the
explicit hypothesis `hP1`); `comp_elliptic_level` discharges `hP1` by leaf H3 and `M·M = 0` by
leaf R1, for both components `W₁, W₂` in the two-component case of the theta dichotomy on the
level quotient `B = (J × J')/Γ_n`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.TDichR9R2

open RamanujanWeil.Arith.Deuring.Geom.G7

section Generic

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **The leaf R2 conclusion for a closed subscheme `Z` of `B`.** `Z` has genus `1`, is smooth
over `k`, has a rational point, and for every rational point `σ` there are an abelian variety `C`
of dimension one and an isomorphism `e : C ≅ Z` over `k` with `e(0) = σ` such that
`e ≫ ι ≫ transl(ι(σ))⁻¹ : C ⟶ B` is a homomorphism (`ι : Z ↪ B`). -/
def CompElliptic (B : Over (Spec (.of k))) [GrpObj B] (Z : B.left.IdealSheafData) : Prop :=
  genus (Z.subschemeι ≫ B.hom) = 1 ∧ Smooth (Z.subschemeι ≫ B.hom) ∧
    (∃ σ : Spec (.of k) ⟶ Z.subscheme, σ ≫ Z.subschemeι ≫ B.hom = 𝟙 _) ∧
    ∀ (σ : Spec (.of k) ⟶ Z.subscheme) (hσ : σ ≫ Z.subschemeι ≫ B.hom = 𝟙 _),
      ∃ (C : Over (Spec (.of k))) (_ : GrpObj C) (_ : AlgebraicGeometry.IsAbelianVariety k C)
        (e : C.left ≅ Z.subscheme), e.hom ≫ Z.subschemeι ≫ B.hom = C.hom ∧
        η[C].left ≫ e.hom = σ ∧ Stacks.Groupoids.abelianVarietyDimension C = 1 ∧
        ∃ φ : C ⟶ B, IsMonHom φ ∧
          φ.left = e.hom ≫ Z.subschemeι ≫
            (ThetaJ.transl (H4.imPt (Z.subschemeι ≫ B.hom) σ hσ Z.subschemeι rfl)⁻¹).left

/-- A space with at most one point does not have dimension one. -/
theorem not_subsingleton_of_dim_eq_one {X : Type*} [TopologicalSpace X]
    (h : topologicalKrullDim X = ((1 : ℕ) : WithBot ℕ∞)) : ¬ Subsingleton X := by
  intro hs
  have h0 : topologicalKrullDim X ≤ 0 :=
    AlgebraicGeometry.MultiplePointLength.topologicalKrullDim_le_zero_of_subsingleton X
  rw [h] at h0
  exact absurd h0 (by norm_num)

omit [IsAlgClosed k] in
/-- The genus of a closed subscheme only depends on the subscheme. -/
theorem genus_congr {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) {Z Z' : Y.IdealSheafData}
    (h : Z = Z') : genus (Z.subschemeι ≫ p) = genus (Z'.subschemeι ≫ p) := by
  subst h
  rfl

/-- **No genus drop under normalization, so smooth.** Let `X` be an integral proper curve of
genus `1` over `k = k̄`, with a `k`-morphism `ι : X ⟶ Y` injective on points into a `k`-scheme `Y`
in which every smooth proper genus-`0` curve maps to a point. Then `X` is smooth over `k`: its
normalization has genus `≤ 1` (Tag 0CE4); if it had genus `0`, then `X^ν ⟶ X ⟶ Y` would be
constant, and as `X^ν ⟶ X` is surjective, `X` would be a single point. So the genus does not
drop and the equality case of Tag 0CE4 applies. -/
theorem smooth_of_genus_eq_one {X : Scheme.{u}} (g : X ⟶ Spec (.of k)) [IsProper g]
    [IsIntegral X] (hX : topologicalKrullDim X = ((1 : ℕ) : WithBot ℕ∞)) (hg : genus g = 1)
    {Y : Scheme.{u}} (pY : Y ⟶ Spec (.of k)) (incl : X ⟶ Y) (hι : Function.Injective incl.base)
    (hι' : incl ≫ pY = g)
    (hP1 : ∀ {T : Scheme.{u}} (sT : T ⟶ Spec (.of k)) [IsProper sT] [Smooth sT] [IsCurve k sT],
      genus sT = 0 → ∀ φ : T ⟶ Y, φ ≫ pY = sT → ∃ b, ∀ y, φ.base y = b) :
    Smooth g := by
  have hX1 : topologicalKrullDim X ≤ 1 := by rw [hX]; exact le_of_eq rfl
  obtain ⟨hle, hsm⟩ := TDichR8.genus_normalization_le_and_smooth_of_eq g hX1
  refine hsm ?_
  rw [hg] at hle ⊢
  by_contra hne
  have h0 : genus (normalizationOverField k g ≫ g) = 0 := by omega
  haveI : IsVariety k g := { }
  have hV := isVariety_normalizationOverField k g
  haveI : IsIntegral (normalizationSchemeOverField k g) := hV.toIsIntegral
  have hdν : topologicalKrullDim (normalizationSchemeOverField k g) = 1 := by
    rw [topologicalKrullDim_normalizationSchemeOverField k g, hX]; rfl
  haveI hC : IsCurve k (normalizationOverField k g ≫ g) := (isCurve_iff k _).2 ⟨hV, hdν⟩
  haveI : IsProper (normalizationOverField k g ≫ g) := isProper_normalizationOverField_comp k g
  haveI : LocallyOfFiniteType (normalizationOverField k g ≫ g) := hC.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian (normalizationSchemeOverField k g) :=
    LocallyOfFiniteType.isLocallyNoetherian (normalizationOverField k g ≫ g)
  haveI : IsNormal (normalizationSchemeOverField k g) :=
    Scheme.isNormal_normalizationScheme X (finite_irreducibleComponents_of_locallyOfFiniteType k g)
  haveI : Smooth (normalizationOverField k g ≫ g) :=
    smooth_of_isRegular_of_perfectField k _
      (isRegular_of_isNormal_of_topologicalKrullDim_le_one _ hdν.le)
  obtain ⟨b, hb⟩ := hP1 (normalizationOverField k g ≫ g) h0 (normalizationOverField k g ≫ incl)
    (by rw [Category.assoc, hι'])
  haveI : IsFinite (normalizationOverField k g) := isFinite_normalizationOverField k g
  haveI : IsDominant (normalizationOverField k g) := isDominant_normalizationOverField k g
  have hsurj : Function.Surjective (normalizationOverField k g).base := by
    have hcl : IsClosed (Set.range (normalizationOverField k g).base) :=
      (normalizationOverField k g).isClosedMap.isClosed_range
    have hd := (normalizationOverField k g).denseRange
    rw [← Set.range_eq_univ, ← hcl.closure_eq, hd.closure_range]
  apply not_subsingleton_of_dim_eq_one hX
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := hsurj x
  obtain ⟨a', rfl⟩ := hsurj y
  apply hι
  have e1 := hb a
  have e2 := hb a'
  rw [Scheme.Hom.comp_apply] at e1 e2
  rw [e1, e2]

variable (B : Over (Spec (.of k))) [GrpObj B] [AlgebraicGeometry.IsAbelianVariety k B]

/-- **`genus Z = 1`** (leaves A4/H1): for `Z = Z(s)` an integral curve on an abelian surface
with `M · M = 0`, `2 g(Z) = 2 + M·M = 2`. -/
theorem genus_eq_one (h2 : Stacks.Groupoids.abelianVarietyDimension B = 2)
    (hdim : topologicalKrullDim B.left = ((2 : ℕ) : WithBot ℕ∞))
    (M : B.left.Modules) [SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 M]
    (s : Γ(M, ⊤)) (Z : B.left.IdealSheafData)
    (hs : Stacks.RegularSectionSequence.zeroScheme B.left M s = Z) [IsIntegral Z.subscheme]
    (hZ : topologicalKrullDim Z.subscheme = ((1 : ℕ) : WithBot ℕ∞))
    (hMM : intersectionNumber k B.hom (𝟙 _) 2 hdim.le ![M, M] = 0) :
    genus (Z.subschemeι ≫ B.hom) = 1 := by
  have : IsIntegral B.left := GeometricallyIntegral.isIntegral_of_subsingleton B.hom
  haveI : Smooth B.hom := smooth_of_isAbelianVariety k B
  have hneZ : Nonempty Z.subscheme := by
    rcases isEmpty_or_nonempty Z.subscheme with h | h
    · exact (not_subsingleton_of_dim_eq_one hZ ⟨fun a => isEmptyElim a⟩).elim
    · exact h
  have : Nonempty B.left := ⟨Z.subschemeι.base (Classical.arbitrary _)⟩
  have hs0 : s ≠ 0 := by
    refine Stacks.Divisors.ne_zero_of_isEffectiveCartierDivisor_zeroScheme M s ?_
    have hs' : Stacks.Divisors.zeroScheme B.left M s = Z := hs
    rw [hs']
    exact TDichR4G2.isEffectiveCartierDivisor_curve B.hom hdim Z hZ
  have hint : IsIntegral (Stacks.RegularSectionSequence.zeroScheme B.left M s).subscheme := by
    rw [hs]; infer_instance
  have h := TDichR7.two_mul_genus_theta B h2 hdim.le M s hs0 hint
  rw [hMM, genus_congr B.hom hs] at h
  omega

/-- **Leaf R2 (generic form).** On an abelian surface `B` over `k = k̄` in which every smooth
proper genus-`0` curve maps to a point (`hP1`; leaf H3 on the level quotient), let `M` be
invertible with `s ∈ Γ(B, M)` whose zero scheme `Z = Z(s)` is an integral curve, and
`M · M = 0`. Then `Z` is a smooth genus-`1` curve with a rational point, and for every rational
point `σ`, `Z` translated by `-σ` is the image of a homomorphism from an elliptic curve
(`CompElliptic`). -/
theorem comp_elliptic (h2 : Stacks.Groupoids.abelianVarietyDimension B = 2)
    (hdim : topologicalKrullDim B.left = ((2 : ℕ) : WithBot ℕ∞))
    (hP1 : ∀ {T : Scheme.{u}} (sT : T ⟶ Spec (.of k)) [IsProper sT] [Smooth sT] [IsCurve k sT],
      genus sT = 0 → ∀ φ : T ⟶ B.left, φ ≫ B.hom = sT → ∃ b, ∀ y, φ.base y = b)
    (M : B.left.Modules) [SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 M]
    (s : Γ(M, ⊤)) (Z : B.left.IdealSheafData)
    (hs : Stacks.RegularSectionSequence.zeroScheme B.left M s = Z) [IsIntegral Z.subscheme]
    (hZ : topologicalKrullDim Z.subscheme = ((1 : ℕ) : WithBot ℕ∞))
    (hMM : intersectionNumber k B.hom (𝟙 _) 2 hdim.le ![M, M] = 0) :
    CompElliptic B Z := by
  have hg := genus_eq_one B h2 hdim M s Z hs hZ hMM
  have hsm : Smooth (Z.subschemeι ≫ B.hom) :=
    smooth_of_genus_eq_one (Z.subschemeι ≫ B.hom) hZ hg B.hom Z.subschemeι
      Z.subschemeι.isClosedEmbedding.injective rfl hP1
  have hneZ : Nonempty Z.subscheme := by
    rcases isEmpty_or_nonempty Z.subscheme with h | h
    · exact (not_subsingleton_of_dim_eq_one hZ ⟨fun a => isEmptyElim a⟩).elim
    · exact h
  haveI : IsCurve k (Z.subschemeι ≫ B.hom) :=
    isCurve_of_topologicalKrullDim_eq_one k _ (by rw [hZ]; rfl)
  haveI : GeometricallyIrreducible (Z.subschemeι ≫ B.hom) :=
    geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k _ _
  haveI : IsProjectiveVariety k (Z.subschemeι ≫ B.hom) :=
    (isProjectiveVariety_iff k _).2
      ⟨inferInstance, isProjectiveMorphism_of_isProper_of_isCurve k _⟩
  refine ⟨hg, hsm, Stacks.AbelMap.exists_section_of_isSepClosed _, fun σ hσ => ?_⟩
  exact H4.elliptic_of_genus_one B (Z.subschemeι ≫ B.hom) hg σ hσ Z.subschemeι rfl

end Generic

end RamanujanWeil.Arith.TDichR9R2

namespace RamanujanWeil.Arith.Deuring.Geom.G7.TDichR9R2

/-! ### Specialization to the level quotient -/

section Level

set_option linter.unusedSectionVars false

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  RamanujanWeil.Arith RamanujanWeil.Arith.Deuring.Geom.G7
  RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil
  RamanujanWeil.Arith.Deuring.Geom.G7.LevelIface Stacks.Groupoids
  RamanujanWeil.Arith.Deuring.Geom.G7.TDichR4P3 RamanujanWeil.Arith.TDichR5G1
  RamanujanWeil.Arith.Deuring.Geom.G7.TDichR5G1 RamanujanWeil.Arith.TDichR7R1
  RamanujanWeil.Arith.Deuring.Geom.G7.TDichR7R1 RamanujanWeil.Arith.TDichR9R2

variable {K : Type u} [Field K] [Fintype K] {W W' : WeierstrassCurve K} [W.IsElliptic]
  [W'.IsElliptic] {S : Jac.JacSite W} {S' : Jac.JacSite W'}

/-- A top-dimensional component of `Θ = Z(t)` on the level quotient is a curve. -/
theorem topologicalKrullDim_comp_level {ℓ : ℕ} (hℓ : ℓ.Prime)
    {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))}
    {hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)} {n : ℕ} {G : Glue (Γ ℓ v n)}
    (P : LevelPolarization S S' v hv n G) :
    letI := isInvertible_L P
    haveI := isIntegral_B G
    ∀ (t : Γ(P.L, ⊤)) (_ : t ≠ 0) (Wc : TopDimIntegralSubscheme (thetaSheaf P.L t)),
      topologicalKrullDim Wc.1.subscheme = ((1 : ℕ) : WithBot ℕ∞) := by
  letI := isInvertible_L P
  haveI := isIntegral_B G
  intro t ht Wc
  haveI : Smooth G.B.hom := smooth_of_isAbelianVariety (AlgebraicClosure K) G.B
  have := Wc.2.1
  have hgen : IsGenericPoint Wc.genericPt (Wc.1.support : Set G.B.left) :=
    Stacks.AlgebraicGeometry.CoherentDevissageGlue.isGenericPoint_subschemeι_genericPoint Wc.1
  have hneΘ : Nonempty (Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subscheme := by
    have hmem := Wc.2.2.1 hgen.mem
    rw [Stacks.Chow.supp_pushforwardStructureSheaf] at hmem
    obtain ⟨z, -⟩ := hmem
    exact ⟨z⟩
  have hΘ := TDich3.topologicalKrullDim_theta_eq (AlgebraicClosure K) G.B.hom P.L
    (topologicalKrullDim_B' hℓ G) t ht
  rw [Wc.2.2.2, topologicalKrullDim_supp_thetaSheaf]
  exact hΘ

set_option maxHeartbeats 4000000 in
/-- **Leaf R2 (dichotomy) for the level quotient.** For `B = (J × J')/Γ_n` (`ℓ` prime,
invertible in `K̄`) with its level polarization `P` and `0 ≠ t ∈ Γ(B, P.L)`: in the
two-component case of the theta dichotomy (`Θ = Z(t)` has exactly two distinct components
`W₁ ≠ W₂`, of multiplicity `1` and degree `P.L · W_i = 1`), each `W_i` is a smooth genus-`1` curve
over `K̄` with a rational point, and for every rational point `σ` of `W_i` there are an elliptic
curve `C` (abelian variety of dimension one) and an isomorphism `e : C ≅ W_i` over `K̄` with
`e(0) = σ` such that `e ≫ (W_i ↪ B) ≫ transl(σ)⁻¹ : C ⟶ B` is a homomorphism. -/
theorem comp_elliptic_level {ℓ : ℕ} (hℓ : ℓ.Prime) (hk : IsUnit (ℓ : AlgebraicClosure K))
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
      CompElliptic G.B W₁.1 ∧ CompElliptic G.B W₂.1 := by
  letI := isInvertible_L P
  haveI := isIntegral_B G
  intro t ht W₁ W₂ hne hall hm₁ hm₂ hdeg₁ hdeg₂
  obtain ⟨M₁, hM₁, s₁, M₂, hM₂, s₂, hs₁, hs₂, h11, h22, -, -, -⟩ :=
    two_comp_numbers_level hℓ P t ht W₁ W₂ hne hall hm₁ hm₂ hdeg₁ hdeg₂
  have hP1 : ∀ {T : Scheme.{u}} (sT : T ⟶ Spec (.of (AlgebraicClosure K))) [IsProper sT]
      [Smooth sT] [IsCurve (AlgebraicClosure K) sT], genus sT = 0 →
      ∀ φ : T ⟶ G.B.left, φ ≫ G.B.hom = sT → ∃ b, ∀ y, φ.base y = b := by
    intro T sT _ _ _ h0 φ hφ
    exact H3.P1_to_B_const G hℓ hk sT h0 φ hφ
  have := W₁.2.1
  have := W₂.2.1
  exact ⟨comp_elliptic G.B (abDim_B hℓ G) (topologicalKrullDim_B hℓ G) hP1 M₁ s₁ W₁.1 hs₁
      (topologicalKrullDim_comp_level hℓ P t ht W₁) h11,
    comp_elliptic G.B (abDim_B hℓ G) (topologicalKrullDim_B hℓ G) hP1 M₂ s₂ W₂.1 hs₂
      (topologicalKrullDim_comp_level hℓ P t ht W₂) h22⟩

end Level

end RamanujanWeil.Arith.Deuring.Geom.G7.TDichR9R2
