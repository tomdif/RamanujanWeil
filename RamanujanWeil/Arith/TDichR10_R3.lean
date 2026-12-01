import RamanujanWeil.Arith.TDichR9_R2
import RamanujanWeil.Arith.TDichR6_G3
import RamanujanWeil.Arith.TAlb0_A18
import RamanujanWeil.Arith.TAlbR2_A16
import RamanujanWeil.Arith.DeuringG7Prod
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Zero
import StacksFrontier.AlgebraicGeometry.Divisors.ClosedSubschemeDimensionDrop

/-!
# Leaf R3 (dichotomy): the addition map `C₁ × C₂ → B` is an isomorphism

Two-component case of the theta dichotomy on an abelian surface `B` over `k = k̄`:
`Θ = W₁ + W₂` with `W_i` smooth genus-one curves (leaf R2) and `O(W₁) · W₂ = 1` (leaf R1).

* (`isIso_of_finrank_eq_one`) the scheme-theoretic intersection `E = W₁ ∩ W₂` (as a closed
  subscheme of `W₂`) has dimension `≤ 0` and `dim_k Γ(E, 𝒪_E) = (O(W₁) · W₂) = 1` (leaf N3), so
  it is finite over `k`, hence affine, and `E ≅ Spec k`.
* Choose the common point `σ` of `W₁ ∩ W₂` as base point for both components; leaf R2/H4 gives
  elliptic curves `C_i ≅ W_i` and homomorphisms `φ_i : C_i → B`, `φ_i = (W_i ↪ B) ∘ t_{-σ}`.
* `a = φ₁ · φ₂⁻¹ : C₁ × C₂ → B` is a homomorphism (`B` is commutative). Its kernel is
  `C₁ ×_B C₂ ≅ W₁ ∩ W₂ = Spec k` (`mono_of_trivial_ker`), so `a` is a monomorphism.
* `a` is proper and a monomorphism, so locally quasi-finite, hence finite, hence a closed
  immersion. Its source has dimension `1 + 1 = 2 = dim B`, so it meets the generic point of the
  integral `B` and is surjective; a surjective closed immersion into a reduced scheme is an iso.
* `e := a⁻¹ : B ≅ C₁ × C₂` is a homomorphism (leaf A18).

`add_iso` is the generic statement (inputs: R2's conclusion for both components and
`E ≅ Spec k`); `add_iso_level` is the level-quotient form producing the right disjunct of
`ThetaDichotomyLvl` in the two-component case, and `theta_dichotomy_level_R3` combines it with
G1+G3.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory Opposite
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.TDichR10R3

open RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.TDichR9R2

/-! ### A zero-dimensional `k`-scheme with one-dimensional global sections is `Spec k` -/

section Point

variable {k : Type u} [Field k]

/-- **A zero-dimensional finite type `k`-scheme `Y` with `dim_k Γ(Y, 𝒪_Y) = 1` is `Spec k`.**
`Y` is finite over `k`, hence affine, and `k → Γ(Y, 𝒪_Y)` is bijective. -/
theorem isIso_of_finrank_eq_one {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) [QuasiCompact g]
    [LocallyOfFiniteType g] (hd : topologicalKrullDim Y ≤ 0)
    (hr : letI : Algebra k Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
      Module.finrank k Γ(Y, ⊤) = 1) : IsIso g := by
  letI : Algebra k Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
  have hnt : Nontrivial Γ(Y, ⊤) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have := Module.finrank_zero_of_subsingleton (R := k) (M := Γ(Y, ⊤))
    omega
  have hfin : IsFinite g := by
    rcases isEmpty_or_nonempty Y with _ | hne
    · infer_instance
    · have _ : Nonempty (TopologicalSpace.IrreducibleCloseds Y) :=
        ⟨⟨closure {Classical.choice hne}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
      exact isFinite_of_finiteType_of_dimension_zero k g (le_antisymm hd Order.krullDim_nonneg)
  haveI : IsAffine Y := isAffine_of_isAffineHom g
  -- `k → Γ(Y)` is bijective
  have hbij : Function.Bijective (algebraMap k Γ(Y, ⊤)) := by
    refine ⟨(algebraMap k Γ(Y, ⊤)).injective, fun y => ?_⟩
    have htop : (⊥ : Subalgebra k Γ(Y, ⊤)) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one hr
    have hy : y ∈ (⊥ : Subalgebra k Γ(Y, ⊤)) := htop ▸ Algebra.mem_top
    exact Algebra.mem_bot.mp hy
  have hiso1 : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have hiso2 : IsIso g.appTop := by
    have : g.appTop = (Scheme.ΓSpecIso (.of k)).hom ≫ ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop) :=
      by rw [Iso.hom_inv_id_assoc]
    rw [this]
    infer_instance
  have hnat := Scheme.toSpecΓ_naturality g
  have : g = (Y.toSpecΓ ≫ Spec.map g.appTop) ≫ inv (Spec (.of k)).toSpecΓ := by
    rw [← hnat, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [this]
  infer_instance

end Point

/-! ### Homomorphisms with trivial kernel are monomorphisms -/

section Group

variable {C : Type*} [Category C] [CartesianMonoidalCategory C]

/-- A homomorphism of group objects with trivial kernel (on `T`-points) is a monomorphism. -/
theorem mono_of_trivial_ker {G H : C} [GrpObj G] [GrpObj H] (f : G ⟶ H) [IsMonHom f]
    (h : ∀ {T : C} (z : T ⟶ G), z ≫ f = 1 → z = 1) : Mono f := by
  constructor
  intro T x y hxy
  have h1 : (x * y⁻¹) ≫ f = 1 := by
    rw [MonObj.mul_comp, GrpObj.inv_comp, hxy, mul_inv_cancel]
  exact mul_inv_eq_one.mp (h _ h1)

end Group

/-! ### The generic statement -/

section Generic

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- `(toUnit T).left` is the structure morphism of `T`. -/
theorem toUnit_left (T : Over (Spec (.of k))) : (toUnit T).left = T.hom := by
  simpa using Over.w (toUnit T)

theorem one_left {T C : Over (Spec (.of k))} [MonObj C] :
    (1 : T ⟶ C).left = T.hom ≫ η[C].left := by
  rw [Hom.one_def, Over.comp_left, toUnit_left]

variable (B : Over (Spec (.of k))) [GrpObj B] [AlgebraicGeometry.IsAbelianVariety k B]

/-- **Leaf R3 (generic form).** Let `B` be an abelian surface over `k = k̄` and `Z₁, Z₂` closed
subschemes satisfying the leaf-R2 conclusion (`CompElliptic`), whose scheme-theoretic
intersection `Z₂ ×_B Z₁` is a single reduced `k`-point (`Z₂ ×_B Z₁ ⟶ Spec k` is an isomorphism).
Then there are elliptic curves `C₁, C₂` and an isomorphism of group schemes `B ≅ C₁ × C₂`. -/
theorem add_iso (hdim : topologicalKrullDim B.left = ((2 : ℕ) : WithBot ℕ∞))
    (Z₁ Z₂ : B.left.IdealSheafData) (h₁ : CompElliptic B Z₁) (h₂ : CompElliptic B Z₂)
    (hP : IsIso (pullback.fst Z₂.subschemeι Z₁.subschemeι ≫ Z₂.subschemeι ≫ B.hom)) :
    ∃ (C₁ C₂ : Over (Spec (.of k))) (_ : GrpObj C₁) (_ : GrpObj C₂)
      (_ : AlgebraicGeometry.IsAbelianVariety k C₁)
      (_ : AlgebraicGeometry.IsAbelianVariety k C₂),
      Stacks.Groupoids.abelianVarietyDimension C₁ = 1 ∧
      Stacks.Groupoids.abelianVarietyDimension C₂ = 1 ∧
      ∃ e : B ≅ C₁ ⊗ C₂, IsMonHom e.hom := by
  set gP := pullback.fst Z₂.subschemeι Z₁.subschemeι ≫ Z₂.subschemeι ≫ B.hom with hgP
  let p : Spec (.of k) ⟶ pullback Z₂.subschemeι Z₁.subschemeι := inv gP
  let σ₂ : Spec (.of k) ⟶ Z₂.subscheme := p ≫ pullback.fst _ _
  let σ₁ : Spec (.of k) ⟶ Z₁.subscheme := p ≫ pullback.snd _ _
  have hσ₂ : σ₂ ≫ Z₂.subschemeι ≫ B.hom = 𝟙 _ := by
    show p ≫ (pullback.fst _ _ ≫ Z₂.subschemeι ≫ B.hom) = _
    exact IsIso.inv_hom_id gP
  have hc : σ₁ ≫ Z₁.subschemeι = σ₂ ≫ Z₂.subschemeι := by
    simp only [σ₁, σ₂, Category.assoc, pullback.condition]
  have hσ₁ : σ₁ ≫ Z₁.subschemeι ≫ B.hom = 𝟙 _ := by
    rw [← Category.assoc, hc, Category.assoc, hσ₂]
  obtain ⟨C₁, _, _, e₁, he₁, hη₁, hd₁, φ₁, hφ₁, hφ₁l⟩ := h₁.2.2.2 σ₁ hσ₁
  obtain ⟨C₂, _, _, e₂, he₂, hη₂, hd₂, φ₂, hφ₂, hφ₂l⟩ := h₂.2.2.2 σ₂ hσ₂
  -- the two base points agree in `B`
  have hpt : H4.imPt (Z₁.subschemeι ≫ B.hom) σ₁ hσ₁ Z₁.subschemeι rfl =
      H4.imPt (Z₂.subschemeι ≫ B.hom) σ₂ hσ₂ Z₂.subschemeι rfl := by
    ext1
    exact hc
  rw [hpt] at hφ₁l
  set b := H4.imPt (Z₂.subschemeι ≫ B.hom) σ₂ hσ₂ Z₂.subschemeι rfl
  haveI : IsCommMonObj B := isCommMonObj_of_isProper_of_geometricallyIntegral B
  -- the translation is an isomorphism
  have htr : ThetaJ.transl b⁻¹ = (TAlbR2A16.tr b⁻¹).hom := by
    show 𝟙 B * (toUnit B ≫ b⁻¹) = (toUnit B ≫ b⁻¹) * 𝟙 B
    exact mul_comm _ _
  haveI : IsIso (ThetaJ.transl b⁻¹).left := by
    rw [htr]
    exact inferInstanceAs (IsIso ((Over.forget _).mapIso (TAlbR2A16.tr b⁻¹)).hom)
  -- the kernel of `φ₁ · φ₂⁻¹` is trivial
  have hcore : ∀ {T : Over (Spec (.of k))} (z₁ : T ⟶ C₁) (z₂ : T ⟶ C₂),
      z₁ ≫ φ₁ = z₂ ≫ φ₂ → z₁ = 1 ∧ z₂ = 1 := by
    intro T z₁ z₂ hz
    have hzl := congrArg CommaMorphism.left hz
    simp only [Over.comp_left, hφ₁l, hφ₂l] at hzl
    have hu : (z₂.left ≫ e₂.hom) ≫ Z₂.subschemeι = (z₁.left ≫ e₁.hom) ≫ Z₁.subschemeι := by
      rw [← cancel_mono (ThetaJ.transl b⁻¹).left]
      simpa only [Category.assoc] using hzl.symm
    have hw : pullback.lift _ _ hu ≫ gP = (T.hom ≫ p) ≫ gP := by
      show _ = (T.hom ≫ inv gP) ≫ gP
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, hgP, pullback.lift_fst_assoc,
        Category.assoc, he₂]
      exact Over.w z₂
    have hw' := (cancel_mono gP).1 hw
    have hu₂ : z₂.left ≫ e₂.hom = T.hom ≫ σ₂ := by
      have := congrArg (· ≫ pullback.fst _ _) hw'
      simpa only [pullback.lift_fst, Category.assoc] using this
    have hu₁ : z₁.left ≫ e₁.hom = T.hom ≫ σ₁ := by
      have := congrArg (· ≫ pullback.snd _ _) hw'
      simpa only [pullback.lift_snd, Category.assoc] using this
    refine ⟨Over.OverMorphism.ext ?_, Over.OverMorphism.ext ?_⟩
    · rw [one_left, ← cancel_mono e₁.hom, hu₁, Category.assoc, hη₁]
    · rw [one_left, ← cancel_mono e₂.hom, hu₂, Category.assoc, hη₂]
  -- the addition map `a = φ₁ · φ₂⁻¹`
  let a : C₁ ⊗ C₂ ⟶ B := (fst C₁ C₂ ≫ φ₁) * (snd C₁ C₂ ≫ φ₂)⁻¹
  haveI : IsMonHom a := by
    show IsMonHom (lift (fst C₁ C₂ ≫ φ₁) (snd C₁ C₂ ≫ φ₂)⁻¹ ≫ μ[B])
    infer_instance
  haveI : Mono a := mono_of_trivial_ker a (fun {T} z hz => by
    have hz' : (z ≫ fst C₁ C₂) ≫ φ₁ = (z ≫ snd C₁ C₂) ≫ φ₂ := by
      have h := hz
      rw [MonObj.comp_mul, GrpObj.comp_inv, mul_inv_eq_one] at h
      simpa only [Category.assoc] using h
    obtain ⟨h1, h2⟩ := hcore _ _ hz'
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [h1, MonObj.one_comp]
    · rw [h2, MonObj.one_comp])
  -- `a` is a closed immersion
  haveI : AlgebraicGeometry.IsAbelianVariety k (C₁ ⊗ C₂) := isAbelianVariety_tensor C₁ C₂
  have hpa : IsProper a.left := by
    have : IsProper (a.left ≫ B.hom) := by rw [Over.w a]; infer_instance
    exact IsProper.of_comp _ B.hom
  haveI : Mono a.left := inferInstance
  haveI : LocallyQuasiFinite a.left := inferInstance
  haveI : IsFinite a.left :=
    (IsFinite.iff_isProper_and_locallyQuasiFinite _).2 ⟨hpa, inferInstance⟩
  haveI : IsClosedImmersion a.left :=
    (IsClosedImmersion.iff_isFinite_and_mono _).2 ⟨inferInstance, inferInstance⟩
  -- dimensions: `dim (C₁ × C₂) = 2 = dim B`
  have hdA : topologicalKrullDim (C₁ ⊗ C₂).left = ((2 : ℕ) : WithBot ℕ∞) := by
    have h := topologicalKrullDim_pullback k C₁.hom C₂.hom
    change topologicalKrullDim (pullback C₁.hom C₂.hom : Scheme.{u}) = _
    rw [h, Stacks.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension C₁,
      Stacks.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension C₂, hd₁, hd₂]
    rfl
  haveI : IsIntegral B.left := GeometricallyIntegral.isIntegral_of_subsingleton B.hom
  haveI : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
  haveI : CompactSpace B.left := by
    have : QuasiCompact B.hom := inferInstance
    exact (quasiCompact_iff_compactSpace B.hom).mp this
  haveI : TopologicalSpace.NoetherianSpace B.left := inferInstance
  have hsurj : Surjective a.left := by
    constructor
    by_contra hns
    have hgen : ∀ x ∈ genericPoints B.left, x ∉ Set.range a.left.base := by
      intro x hx hxr
      apply hns
      have hcl : IsClosed (Set.range a.left.base) :=
        (IsClosedImmersion.isClosedEmbedding a.left).isClosed_range
      have hcx : closure {x} = (Set.univ : Set B.left) := by
        have h : closure {x} ∈ irreducibleComponents B.left := hx
        rw [irreducibleComponents_eq_singleton] at h
        exact h
      intro y
      have hy : y ∈ closure {x} := hcx ▸ Set.mem_univ y
      exact hcl.closure_subset_iff.2 (Set.singleton_subset_iff.2 hxr) hy
    have h := Stacks.Divisors.topologicalKrullDim_add_one_le_of_forall_genericPoints_notMem
      a.left hgen
    rw [hdA, hdim] at h
    norm_cast at h
  haveI : IsIso a.left := isIso_of_isClosedImmersion_of_surjective a.left
  haveI : IsIso ((Over.forget _).map a) := (inferInstance : IsIso a.left)
  haveI : IsIso a := isIso_of_reflects_iso a (Over.forget _)
  haveI : IsMonHom (asIso a).hom := by rw [asIso_hom]; infer_instance
  exact ⟨C₁, C₂, inferInstance, inferInstance, inferInstance, inferInstance, hd₁, hd₂,
    (asIso a).symm, TAlb0.isMonHom_inv (asIso a)⟩

end Generic

end RamanujanWeil.Arith.TDichR10R3
/-! ### The intersection `W₁ ∩ W₂` is a single reduced point -/

namespace RamanujanWeil.Arith.TDichR10R3

open RamanujanWeil.Arith.TDichR3N2 Stacks.Groupoids

attribute [local instance] RamanujanWeil.Arith.TDichR3N2.isInvertible_pullback'

section Inter

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]

/-- **Intersection number one ⇒ the scheme-theoretic intersection is `Spec k`** (leaf N3 plus
`isIso_of_finrank_eq_one`). Let `D ⊆ X` be an integral curve and `M` invertible with a section
`s` whose zero scheme `Z = Z(s)` does not contain `D`. If `(M · D) = 1`, then
`D ×_X Z ⟶ Spec k` is an isomorphism. -/
theorem isIso_inter (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    (s : Γ(M, ⊤)) (D : X.IdealSheafData) [IsIntegral D.subscheme]
    (hd : topologicalKrullDim D.subscheme ≤ ((1 : ℕ) : WithBot ℕ∞)) (Z : X.IdealSheafData)
    (hZ : Stacks.RegularSectionSequence.zeroScheme X M s = Z) (hCD : ¬ Z ≤ D)
    (h1 : intersectionNumber k f D.subschemeι 1 hd ![M] = 1) :
    IsIso (pullback.fst D.subschemeι Z.subschemeι ≫ D.subschemeι ≫ f) := by
  subst hZ
  have h := (TDichR5N3.curve_int_nonneg k f M s D hd hCD).2
  rw [h1] at h
  have hr : TDichR5N3.subFinrank k f D.subschemeι
      ((Stacks.RegularSectionSequence.zeroScheme X M s).comap D.subschemeι) = 1 := by
    exact_mod_cast h.symm
  -- `dim (Z ∩ D) ≤ 0`: it is an effective Cartier divisor on the curve `D`
  let i := D.subschemeι
  let M' := (Scheme.Modules.pullback i).obj M
  let t := Stacks.Divisors.sectionsOfTop M' (pullbackGlobalSections i M s)
  have ht : IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.property t :=
    isRegularSection_of_eval_top_ne_zero M' t (by
      rw [Stacks.Divisors.sectionsOfTop_eval_top]
      exact TDichR5N3.pullbackGlobalSections_ne_zero_of_not_le M s D hCD)
  have hE : zeroScheme D.subscheme M' (t.eval (op ⊤)) =
      (Stacks.RegularSectionSequence.zeroScheme X M s).comap i := by
    rw [Stacks.Divisors.sectionsOfTop_eval_top]
    exact Stacks.Divisors.zeroScheme_pullback i M s
  haveI := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection D.subscheme M' t).mpr ht
  have hdE := topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k f i 0
    hd (zeroScheme D.subscheme M' (t.eval (op ⊤)))
  rw [hE] at hdE
  have hiso : IsIso (((Stacks.RegularSectionSequence.zeroScheme X M s).comap i).subschemeι ≫
      i ≫ f) := by
    have := isIso_of_finrank_eq_one
      ((((Stacks.RegularSectionSequence.zeroScheme X M s).comap i).subschemeι ≫ i) ≫ f)
      (by simpa using hdE) hr
    simpa only [Category.assoc] using this
  -- transport along `Z ∩ D ≅ D ×_X Z`
  have he := Scheme.IdealSheafData.comapIso_hom_fst
    (Stacks.RegularSectionSequence.zeroScheme X M s) i
  have : pullback.fst i (Stacks.RegularSectionSequence.zeroScheme X M s).subschemeι ≫ i ≫ f =
      (Scheme.IdealSheafData.comapIso (Stacks.RegularSectionSequence.zeroScheme X M s) i).inv ≫
        (((Stacks.RegularSectionSequence.zeroScheme X M s).comap i).subschemeι ≫ i ≫ f) := by
    rw [← he, Category.assoc, Iso.inv_hom_id_assoc]
  rw [this]
  infer_instance

end Inter

end RamanujanWeil.Arith.TDichR10R3

namespace RamanujanWeil.Arith.Deuring.Geom.G7.TDichR10R3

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
  RamanujanWeil.Arith.Deuring.Geom.G7.TDichR9R2 RamanujanWeil.Arith.Deuring.Geom.G7.TDichR6G3
  RamanujanWeil.Arith.TDichR10R3

variable {K : Type u} [Field K] [Fintype K] {W W' : WeierstrassCurve K} [W.IsElliptic]
  [W'.IsElliptic] {S : Jac.JacSite W} {S' : Jac.JacSite W'}

set_option maxHeartbeats 4000000 in
/-- **Leaf R3 (dichotomy) for the level quotient.** For `B = (J × J')/Γ_n` (`ℓ` prime, invertible
in `K̄`) with its level polarization `P` and `0 ≠ t ∈ Γ(B, P.L)`: in the two-component case of
the theta dichotomy (`Θ = Z(t)` has exactly two distinct components `W₁ ≠ W₂`, of multiplicity
`1` and degree `P.L · W_i = 1`), `B` is isomorphic, as a group scheme, to a product `C₁ × C₂` of
two elliptic curves (the right disjunct of `ThetaDichotomyLvl`). -/
theorem add_iso_level {ℓ : ℕ} (hℓ : ℓ.Prime) (hk : IsUnit (ℓ : AlgebraicClosure K))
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
      ∃ (C₁ C₂ : Over (Spec (.of (AlgebraicClosure K)))) (_ : GrpObj C₁) (_ : GrpObj C₂)
        (_ : AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) C₁)
        (_ : AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) C₂),
        abelianVarietyDimension C₁ = 1 ∧ abelianVarietyDimension C₂ = 1 ∧
        ∃ e : G.B ≅ C₁ ⊗ C₂, IsMonHom e.hom := by
  letI := isInvertible_L P
  haveI := isIntegral_B G
  intro t ht W₁ W₂ hne hall hm₁ hm₂ hdeg₁ hdeg₂
  haveI : Smooth G.B.hom := smooth_of_isAbelianVariety (AlgebraicClosure K) G.B
  obtain ⟨hc₁, hc₂⟩ := comp_elliptic_level hℓ hk P t ht W₁ W₂ hne hall hm₁ hm₂ hdeg₁ hdeg₂
  obtain ⟨M₁, hM₁, s₁, M₂, hM₂, s₂, hs₁, hs₂, -, -, h21, -, -⟩ :=
    two_comp_numbers_level hℓ P t ht W₁ W₂ hne hall hm₁ hm₂ hdeg₁ hdeg₂
  have := W₂.2.1
  have hd := topologicalKrullDim_comp_le (AlgebraicClosure K) G.B.hom P.L
    (topologicalKrullDim_B' hℓ G).le t ht W₂
  have hfam : (![M₁] : Fin 1 → G.B.left.Modules) = fun _ => M₁ := by
    funext j; fin_cases j; rfl
  have h21' := intersectionNumber_congr_family (AlgebraicClosure K) G.B.hom W₂.1.subschemeι 1
    hd hfam
  rw [← h21'] at h21
  have hCD : ¬ W₁.1 ≤ W₂.1 := not_le_of_ne (AlgebraicClosure K) G.B.hom W₁ W₂ hne
  have hP := isIso_inter (AlgebraicClosure K) G.B.hom M₁ s₁ W₂.1 hd W₁.1 hs₁ hCD h21
  exact add_iso G.B (topologicalKrullDim_B hℓ G) W₁.1 W₂.1 hc₁ hc₂ hP

set_option maxHeartbeats 4000000 in
/-- **G1 + G3 + R3 on the level quotient.** `Θ = Z(t)` is either a single component of
multiplicity `1` and degree `2`, or `B` is isomorphic as a group scheme to a product of two
elliptic curves (the right disjunct of `ThetaDichotomyLvl`). -/
theorem theta_dichotomy_level_R3 {ℓ : ℕ} (hℓ : ℓ.Prime) (hk : IsUnit (ℓ : AlgebraicClosure K))
    {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))}
    {hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)} {n : ℕ} {G : Glue (Γ ℓ v n)}
    (P : LevelPolarization S S' v hv n G) :
    letI := isInvertible_L P
    haveI := isIntegral_B G
    ∀ (t : Γ(P.L, ⊤)) (ht : t ≠ 0),
    (∃ W, (∀ W', W' = W) ∧ compMult P.L t W = 1 ∧
        compDeg (AlgebraicClosure K) G.B.hom P.L (topologicalKrullDim_B' hℓ G).le t ht W = 2) ∨
    ∃ (C₁ C₂ : Over (Spec (.of (AlgebraicClosure K)))) (_ : GrpObj C₁) (_ : GrpObj C₂)
      (_ : AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) C₁)
      (_ : AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) C₂),
      abelianVarietyDimension C₁ = 1 ∧ abelianVarietyDimension C₂ = 1 ∧
      ∃ e : G.B ≅ C₁ ⊗ C₂, IsMonHom e.hom := by
  letI := isInvertible_L P
  haveI := isIntegral_B G
  intro t ht
  rcases theta_dichotomy_level hℓ hk P t ht with h | ⟨W₁, W₂, hne, hall, hm₁, hm₂, hd₁, hd₂⟩
  · exact Or.inl h
  · exact Or.inr (add_iso_level hℓ hk P t ht W₁ W₂ hne hall hm₁ hm₂ hd₁ hd₂)

end Level

end RamanujanWeil.Arith.Deuring.Geom.G7.TDichR10R3

