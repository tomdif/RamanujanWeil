import RamanujanWeil.Arith.TDichR5_G1
import RamanujanWeil.Arith.TDichR4_G2
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.SerreCondition
import StacksFrontier.AlgebraicGeometry.Properties.Serre
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Codimension
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Components
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced

/-!
# Leaf G4 (dichotomy): a multiplicity-one irreducible `Θ` is integral

Let `X` be an integral normal surface, proper over a field `k`, `L` an invertible `𝒪_X`-module,
`0 ≠ t ∈ Γ(X, L)` and `Θ := Z(t)`. Suppose `Θ` has exactly one top-dimensional component `W`
(in the sense of `TopDimIntegralSubscheme (Θ_*𝒪_Θ)`, as in leaf G1) and that `Θ` has multiplicity
`m_W = 1` along it. Then `Θ` is integral, and geometrically integral when `k` is algebraically
closed.

Proof.
* Every irreducible component of `Θ` is one-dimensional: its generic point `η` has
  `dim 𝒪_{X,η} = 1` (Tag 0BCN), and `dim_η X = trdeg κ(η) + dim 𝒪_{X,η} = 2` since `X` is
  irreducible, so `dim {η}‾ = trdeg κ(η) = 1`. Hence `{η}‾` with its reduced structure is a
  top-dimensional component, so it is `W` and `η` is the generic point of `W`. So `Θ` has a
  single irreducible component: it is irreducible.
* `Θ` is an effective Cartier divisor on a normal scheme, so it satisfies `(S₁)` (Tag 0B3S).
* `(R₀)`: a point of `Θ` with zero-dimensional local ring is a generic point of a component,
  hence the generic point of `W`, where `𝒪_{Θ,η}` has length `m_W = 1`, i.e. is a field.
* `(S₁) + (R₀)` gives reducedness (Tag 0344); irreducible + reduced is integral.
* Over an algebraically closed (hence perfect and separably closed) field, integral implies
  geometrically integral (Tags 020I, 020J).

`theta_integral_level` specializes to the level quotient `B = (J × J')/Γ_n`.
-/

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

namespace RamanujanWeil.Arith.TDichR6G4

open RamanujanWeil.Arith.TDichR5G1

/-! ### Commutative algebra: length one over a surjecting ring -/

/-- If `φ : R → A` is surjective and `A` has length one as an `R`-module, then `A` is a field. -/
theorem isField_of_length_eq_one {R A : Type*} [CommRing R] [CommRing A] (φ : R →+* A)
    (hφ : Function.Surjective φ) :
    letI : Module R A := Module.compHom A φ
    Module.length R A = 1 → IsField A := by
  letI : Module R A := Module.compHom A φ
  intro h
  have hs : IsSimpleModule R A := Module.length_eq_one_iff.mp h
  have : Nontrivial A := IsSimpleModule.nontrivial R A
  refine ⟨exists_pair_ne A, mul_comm, fun {a} ha => ?_⟩
  have hspan : (R ∙ a) = ⊤ :=
    (eq_bot_or_eq_top (R ∙ a)).resolve_left (by simpa using ha)
  have h1 : (1 : A) ∈ R ∙ a := hspan ▸ Submodule.mem_top
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h1
  exact ⟨φ r, by rw [mul_comm]; exact hr⟩

/-- `2 = c + 1` in `WithBot ℕ∞` forces `c = 1`. -/
theorem eq_one_of_two_eq_add_one (c : ℕ∞)
    (h : ((1 + 1 : ℕ) : WithBot ℕ∞) = (c : WithBot ℕ∞) + 1) :
    (c : WithBot ℕ∞) = ((1 : ℕ) : WithBot ℕ∞) := by
  have h'' : ((1 + 1 : ℕ) : ℕ∞) = c + 1 := by
    apply WithBot.coe_injective (α := ℕ∞)
    rw [WithBot.coe_add, WithBot.coe_one, ← h]
    first | exact WithBot.coe_natCast _ | rfl | norm_cast | simp
  have hc : c = 1 := by
    induction c using ENat.recTopCoe with
    | top => simp at h''
    | coe n => norm_cast at h''; norm_cast; omega
  subst hc
  first | rfl | simp | norm_cast

/-- An integer-valued length `1` is a length `1`. -/
theorem length_eq_one_of_toNat {R M : Type*} [Ring R] [AddCommGroup M] {_i : Module R M}
    (h : ((Module.length R M).toNat : ℤ) = 1) : Module.length R M = 1 := by
  have h1 : (Module.length R M).toNat = 1 := by exact_mod_cast h
  simpa using (ENat.toNat_eq_iff one_ne_zero).mp h1

/-- A field is a regular local ring. -/
theorem isRegularLocalRing_of_isField {A : Type*} [CommRing A] (h : IsField A) :
    IsRegularLocalRing A := by
  letI F := h.toField
  exact (inferInstance : IsRegularLocalRing A)

section Generic

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  [IsIntegral X] (L : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

include k f in
/-- The generic point of an irreducible component of `Θ` has a one-dimensional closure in `X`. -/
theorem topologicalKrullDim_closure_genericPoint
    (hd2 : topologicalKrullDim X = ((1 + 1 : ℕ) : WithBot ℕ∞)) (t : Γ(L, ⊤)) (ht : t ≠ 0)
    (η : (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme)
    (hη : η ∈ genericPoints (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme) :
    topologicalKrullDim
        (closure ({(Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι η} : Set X)) =
      ((1 : ℕ) : WithBot ℕ∞) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hO : ringKrullDim (X.presheaf.stalk
      ((Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι η)) = 1 :=
    ringKrullDim_stalk_eq_one_of_isEffectiveCartierDivisor _
      (TDich3.isEffectiveCartierDivisor_theta L t ht) η ⟨⟨_, hη⟩, isGenericPoint_closure⟩
  have hAt := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X f
    ((Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι η)
  have hEq := topologicalKrullDimAt_eq_topologicalKrullDim_of_equidimensional k X f
    (TopologicalSpace.Equidimensional.of_preirreducibleSpace X)
    ((Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι η)
  rw [topologicalKrullDim_closure_singleton_eq_trdeg k X f]
  rw [hEq, hd2, hO] at hAt
  exact eq_one_of_two_eq_add_one _ hAt

include k f in
/-- With a unique top-dimensional component `W`, every generic point of `Θ` maps to the generic
point of `W`. -/
theorem genericPt_eq_of_mem_genericPoints
    (hd2 : topologicalKrullDim X = ((1 + 1 : ℕ) : WithBot ℕ∞)) (t : Γ(L, ⊤)) (ht : t ≠ 0)
    (W : TopDimIntegralSubscheme (thetaSheaf L t)) (hW : ∀ W', W' = W)
    (η : (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme)
    (hη : η ∈ genericPoints (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme) :
    W.genericPt = (Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι η := by
  haveI : Nonempty (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme := ⟨η⟩
  set x := (Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι η with hx
  have hsub : ((Stacks.Chow.integralComponentAt x).support : Set X) ⊆
      _root_.SheafOfModules.supp (thetaSheaf L t) := by
    rw [Stacks.Chow.coe_support_integralComponentAt, Stacks.Chow.supp_pushforwardStructureSheaf]
    exact closure_minimal (Set.singleton_subset_iff.mpr ⟨η, rfl⟩)
      (Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι.isClosedEmbedding.isClosed_range
  have hdim : topologicalKrullDim (Stacks.Chow.integralComponentAt x).subscheme =
      topologicalKrullDim (_root_.SheafOfModules.supp (thetaSheaf L t)) := by
    rw [topologicalKrullDim_supp_thetaSheaf, TDich3.topologicalKrullDim_theta_eq k f L hd2 t ht,
      ← topologicalKrullDim_range_eq (Stacks.Chow.integralComponentAt x).subschemeι,
      Scheme.IdealSheafData.range_subschemeι, Stacks.Chow.coe_support_integralComponentAt]
    exact topologicalKrullDim_closure_genericPoint k f L hd2 t ht η hη
  let W' : TopDimIntegralSubscheme (thetaSheaf L t) :=
    ⟨Stacks.Chow.integralComponentAt x, Stacks.Chow.isIntegral_integralComponentAt x, hsub, hdim⟩
  rw [← hW W']
  exact Stacks.Chow.genericPointOf_integralComponentAt x

include k f in
/-- **`Θ` is irreducible** when it has a unique top-dimensional component. -/
theorem irreducibleSpace_theta
    (hd2 : topologicalKrullDim X = ((1 + 1 : ℕ) : WithBot ℕ∞)) (t : Γ(L, ⊤)) (ht : t ≠ 0)
    (W : TopDimIntegralSubscheme (thetaSheaf L t)) (hW : ∀ W', W' = W) :
    IrreducibleSpace (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme := by
  set Y := (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme
  -- `Θ` is nonempty: `W`'s generic point lies in it
  have hne : Nonempty Y := by
    have := W.2.1
    have hgen : IsGenericPoint W.genericPt (W.1.support : Set X) :=
      Stacks.AlgebraicGeometry.CoherentDevissageGlue.isGenericPoint_subschemeι_genericPoint W.1
    have hmem := W.2.2.1 hgen.mem
    rw [Stacks.Chow.supp_pushforwardStructureSheaf] at hmem
    obtain ⟨z, -⟩ := hmem
    exact ⟨z⟩
  -- the generic point of the component through each point
  have hgp : ∀ y : Y, (isIrreducible_irreducibleComponent (x := y)).genericPoint ∈
      genericPoints Y ∧ y ∈ closure {(isIrreducible_irreducibleComponent (x := y)).genericPoint} := by
    intro y
    have hc := (isIrreducible_irreducibleComponent (x := y)).isGenericPoint_genericPoint
      isClosed_irreducibleComponent
    refine ⟨?_, ?_⟩
    · show closure _ ∈ irreducibleComponents Y
      rw [hc.def]
      exact irreducibleComponent_mem_irreducibleComponents y
    · rw [hc.def]; exact mem_irreducibleComponent
  obtain ⟨y₀⟩ := hne
  set g := (isIrreducible_irreducibleComponent (x := y₀)).genericPoint
  have huniv : (Set.univ : Set Y) = closure {g} := by
    refine (Set.eq_univ_iff_forall.mpr fun y => ?_).symm
    obtain ⟨hy1, hy2⟩ := hgp y
    have hinj := (Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι.isClosedEmbedding.injective
    have := hinj ((genericPt_eq_of_mem_genericPoints k f L hd2 t ht W hW _ hy1).symm.trans
      (genericPt_eq_of_mem_genericPoints k f L hd2 t ht W hW _ (hgp y₀).1))
    rw [this] at hy2; exact hy2
  have hirr : IsIrreducible (Set.univ : Set Y) := by
    rw [huniv]; exact isIrreducible_singleton.closure
  exact (irreducibleSpace_def Y).mpr hirr

include k f in
/-- **`Θ` is reduced** when `X` is normal and `Θ` has a unique top-dimensional component, of
multiplicity one: `(S₁)` from Tag 0B3S and `(R₀)` from the multiplicity. -/
theorem isReduced_theta [IsNormal X]
    (hd2 : topologicalKrullDim X = ((1 + 1 : ℕ) : WithBot ℕ∞)) (t : Γ(L, ⊤)) (ht : t ≠ 0)
    (W : TopDimIntegralSubscheme (thetaSheaf L t)) (hW : ∀ W', W' = W)
    (hm : compMult L t W = 1) :
    IsReduced (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι
  rw [isReduced_iff_hasPropertyS1_and_isRegularInCodimension_zero]
  refine ⟨isNormal_effectiveCartierDivisor_hasPropertySk_one X _
    (TDich3.isEffectiveCartierDivisor_theta L t ht), fun y hy => ?_⟩
  have hy0 : ringKrullDim
      ((Stacks.RegularSectionSequence.zeroScheme X L t).subscheme.presheaf.stalk y) = 0 :=
    le_antisymm (by exact_mod_cast hy) ringKrullDim_nonneg_of_nontrivial
  have hyg := (ringKrullDim_stalk_eq_zero_iff_mem_genericPoints _ y).mp hy0
  have hgen := genericPt_eq_of_mem_genericPoints k f L hd2 t ht W hW y hyg
  have hlen := Stacks.Chow.length_stalk_pushforwardStructureSheaf
    (Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι y
    (IsClosedImmersion.isClosedEmbedding _).isInducing
  unfold compMult Stacks.Chow.sheafMultiplicity at hm
  rw [hgen] at hm
  rw [hlen] at hm
  have hlen1 := length_eq_one_of_toNat hm
  have hF := isField_of_length_eq_one _
    ((Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι.stalkMap_surjective y) hlen1
  exact isRegularLocalRing_of_isField hF

include k f in
/-- **Leaf G4 (generic form).** On an integral normal surface `X` proper over `k`, if
`Θ = Z(t)` (`0 ≠ t ∈ Γ(X, L)`, `L` invertible) has a unique top-dimensional component `W` and
multiplicity `m_W = 1` along it, then `Θ` is integral. -/
theorem theta_integral [IsNormal X]
    (hd2 : topologicalKrullDim X = ((1 + 1 : ℕ) : WithBot ℕ∞)) (t : Γ(L, ⊤)) (ht : t ≠ 0)
    (h : ∃ W, (∀ W', W' = W) ∧ compMult L t W = 1) :
    IsIntegral (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme := by
  obtain ⟨W, hW, hm⟩ := h
  have := irreducibleSpace_theta k f L hd2 t ht W hW
  have := isReduced_theta k f L hd2 t ht W hW hm
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- **Leaf G4 (generic form, geometric).** Over an algebraically closed field, `Θ` is moreover
geometrically integral over `k`. -/
theorem theta_geometricallyIntegral [IsAlgClosed k] [IsNormal X]
    (hd2 : topologicalKrullDim X = ((1 + 1 : ℕ) : WithBot ℕ∞)) (t : Γ(L, ⊤)) (ht : t ≠ 0)
    (h : ∃ W, (∀ W', W' = W) ∧ compMult L t W = 1) :
    IsIntegral (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme ∧
      GeometricallyIntegral ((Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι ≫ f) := by
  have hI := theta_integral k f L hd2 t ht h
  refine ⟨hI, ?_⟩
  have : GeometricallyIrreducible ((Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι ≫ f) :=
    geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k _ _
  have : GeometricallyReduced ((Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι ≫ f) :=
    geometricallyReduced_of_isReduced _
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

end Generic

end RamanujanWeil.Arith.TDichR6G4

open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace RamanujanWeil.Arith.Deuring.Geom.G7.TDichR6G4

/-! ### Specialization to the level quotient -/

section Level

set_option linter.unusedSectionVars false

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil
  RamanujanWeil.Arith.Deuring.Geom.G7.LevelIface Stacks.Groupoids
  RamanujanWeil.Arith.Deuring.Geom.G7.TDichR4P3 RamanujanWeil.Arith.TDichR5G1
  RamanujanWeil.Arith.Deuring.Geom.G7.TDichR5G1 RamanujanWeil.Arith.TDichR6G4

variable {K : Type u} [Field K] [Fintype K] {W W' : WeierstrassCurve K} [W.IsElliptic]
  [W'.IsElliptic] {S : Jac.JacSite W} {S' : Jac.JacSite W'}

/-- The level quotient `B` is a normal scheme (it is smooth over `K̄`). -/
theorem isNormal_B {ℓ : ℕ} {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))}
    {n : ℕ} (G : Glue (Γ ℓ v n)) : IsNormal G.B.left :=
  haveI : Smooth G.B.hom := smooth_of_isAbelianVariety (AlgebraicClosure K) G.B
  isNormal_of_smooth_over_field G.B.hom

/-- **Leaf G4 for the level quotient.** For `B = (J × J')/Γ_n` with its level polarization `P`
and `0 ≠ t ∈ Γ(B, P.L)`: if `Θ = Z(t)` has a unique one-dimensional component `W` and
multiplicity `m_W = 1` along it, then `Θ` is integral and geometrically integral over `K̄`. -/
theorem theta_integral_level {ℓ : ℕ} (hℓ : ℓ.Prime)
    {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))}
    {hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)} {n : ℕ} {G : Glue (Γ ℓ v n)}
    (P : LevelPolarization S S' v hv n G) :
    letI := isInvertible_L P
    haveI := isIntegral_B G
    ∀ (t : Γ(P.L, ⊤)) (_ : t ≠ 0),
    (∃ W, (∀ W', W' = W) ∧ compMult P.L t W = 1) →
      IsIntegral (Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subscheme ∧
      GeometricallyIntegral
        ((Stacks.RegularSectionSequence.zeroScheme G.B.left P.L t).subschemeι ≫ G.B.hom) := by
  letI := isInvertible_L P
  haveI := isIntegral_B G
  haveI := isNormal_B G
  intro t ht h
  exact theta_geometricallyIntegral (AlgebraicClosure K) G.B.hom P.L (topologicalKrullDim_B' hℓ G)
    t ht h

end Level

end RamanujanWeil.Arith.Deuring.Geom.G7.TDichR6G4
