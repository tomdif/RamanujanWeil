import RamanujanWeil.Arith.TAlbR8_A10
import RamanujanWeil.Arith.TAlbR8_DegZero
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Difference
import StacksFrontier.AlgebraicGeometry.PicardScheme.Jacobian.CohomologyClassDivisor
import StacksFrontier.AlgebraicGeometry.Picard.HilbertFamilyPicardClass
import StacksFrontier.AlgebraicGeometry.Picard.HilbertPointAddition
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Finrank
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.AffineTarget

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj Opposite
open scoped CategoryTheory.MonObj

/-!
# Leaf A10 (ThetaAlbanese), round 9: G2 on the rational fibres, hence A10 modulo G1′ and G2a

Convention of `TAlbR6_A10`: `D(a, b) = ι b · u(a)⁻¹` on `X × X`, family over the second factor `b`.

Proved (standard axioms):
* `inf_le_mul_of_sup_eq_top`: coprime ideal sheaves, `I ⊓ J ≤ I * J`.
* `exists_rank_divisor`: an effective Cartier divisor on a proper curve over a field is finite
  locally free of some rank `n` over the field, and is empty when `n = 0`.
* `coe_support_pointIdeal`, `pointIdeal_sup_eq_top`: graphs of two relative points with distinct
  values (over a one-point base) have coprime ideals.
* `picardClass_pullback_module'`, `pullbackPicardClass_eq_picardClass_pullback`: comparison of
  the Picard classes of pullbacks in the two spellings.
* **`picardMap_residualClass_eq_zero` (G2 at one rational fibre, G2b + G2c).** For a rational
  point `b ≠ σ` with `D_b^* s₀ ≠ 0`: (G2b) the fibres of `[Δ]` and `[{σ} × X]` are the classes of
  the base-changed point families `I_b`, `I_σ` (`HilbertFamily.schemePullbackClass_picardClass`,
  `pointIdeal_comap_familyBaseChangeMap`); the fibre of `Q(D)` is `[𝒪(Z(D_b^* s₀))]`
  (`picardClass_zeroScheme`); (G2c) `Z(D_b^* s₀) ≤ I_b ⊓ I_σ ≤ I_b · I_σ` (TAlbR6 vanishing + the
  coprimality of distinct points), so `Z = I_b I_σ E` with `E` effective Cartier; `E` is a
  degree-`n` Hilbert family whose class is the fibre of the residual class, which has degree `0`
  by G1′ (`TAlbR7.hasDegreeZero_residualClass`), so `n = 0`, `E = ⊤`, and the residual fibre is `0`.
* **`differenceMapDivisor_of_invDegree_of_genericNonvanishing`**: `DifferenceMapDivisor` from the A1
  data, G1′ (`InvCurveDegreeTwo`) and G2a, via `TAlbR8.differenceMapDivisor_of_points_mem` on
  `U ∖ {σ}` (nonempty: `X` is irreducible of dimension one, `σ` is a closed point).

Remaining explicit hypotheses:
* (G1′) `InvCurveDegreeTwo T S hX hk f hf L₀ hL` (parallel agent).
* (G2a) `∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∀ g : baseObj ⟶ curveObj, g(pt) ∈ U →
  fibreSection T S hX hk f hf L₀ s₀ g ≠ 0`, i.e. `D_b^* s₀ ≠ 0` on `X × {b}` for rational `b` in a
  nonempty open set (the curve `ι b · ι σ · (ι ·)⁻¹` is not contained in `Θ`); this needs that
  `X` is not stable under translations by an infinite set (genus 2 ≠ 1), not in the library.
-/

universe u

noncomputable section

namespace RamanujanWeil.Arith.TAlbR9

open Stacks.PicardFunctor RamanujanWeil.Arith.TAlb2 RamanujanWeil.Arith.TAlbR3
  RamanujanWeil.Arith.TAlbR2 RamanujanWeil.Arith.TAlbR6 RamanujanWeil.Arith.TAlbR7

section Generic

/-- Coprime ideal sheaves: `I ⊔ J = ⊤ ⇒ I ⊓ J ≤ I * J`. -/
theorem inf_le_mul_of_sup_eq_top {X : Scheme.{u}} (I J : X.IdealSheafData) (h : I ⊔ J = ⊤) :
    I ⊓ J ≤ I * J := by
  intro U
  have hU : I.ideal U ⊔ J.ideal U = ⊤ := by
    exact congrFun (congrArg Scheme.IdealSheafData.ideal h) U
  show I.ideal U ⊓ J.ideal U ≤ I.ideal U * J.ideal U
  rw [Ideal.mul_eq_inf_of_coprime hU]

end Generic


section Rank

/-- **An effective Cartier divisor on a proper curve over a field is finite locally free of some
rank `n` over the field, and it is empty when `n = 0`.** -/
theorem exists_rank_divisor (k : Type u) [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k))
    [IsProper p] (hdim : topologicalKrullDim Y ≤ 1) (E : Y.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor E] :
    ∃ n : ℕ, Stacks.Morphisms.IsFiniteLocallyFreeOfRank (E.subschemeι ≫ p) n ∧
      (n = 0 → E = ⊤) := by
  haveI : IsFinite (E.subschemeι ≫ p) := isFinite_divisorSubscheme k p hdim E
  haveI : IsAffine E.subscheme := isAffine_of_isAffineHom (E.subschemeι ≫ p)
  letI alg : Algebra Γ(Spec (.of k), ⊤) Γ(E.subscheme, ⊤) :=
    (E.subschemeι ≫ p).appTop.hom.toAlgebra
  have halg : algebraMap Γ(Spec (.of k), ⊤) Γ(E.subscheme, ⊤) = (E.subschemeι ≫ p).appTop.hom :=
    RingHom.algebraMap_toAlgebra _
  haveI : Module.Finite Γ(Spec (.of k), ⊤) Γ(E.subscheme, ⊤) := (E.subschemeι ≫ p).finite_appTop
  haveI : Module.Flat Γ(Spec (.of k), ⊤) Γ(E.subscheme, ⊤) := (E.subschemeι ≫ p).flat_appTop
  have hfield : IsField Γ(Spec (.of k), ⊤) :=
    MulEquiv.isField (Field.toIsField k) (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv
  have hsub : ∀ q q' : PrimeSpectrum Γ(Spec (.of k), ⊤), q = q' := by
    letI := hfield.toField
    intro q q'
    ext1
    rw [Ideal.eq_bot_of_prime q.asIdeal, Ideal.eq_bot_of_prime q'.asIdeal]
  obtain ⟨q₀⟩ : Nonempty (PrimeSpectrum Γ(Spec (.of k), ⊤)) := by
    letI := hfield.toField
    infer_instance
  refine ⟨Module.rankAtStalk (R := Γ(Spec (.of k), ⊤)) Γ(E.subscheme, ⊤) q₀, ?_, fun h0 => ?_⟩
  · rw [Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_module_of_isAffine _ _ halg,
      Module.isFiniteLocallyFreeOfRank_iff_rankAtStalk_eq]
    intro q
    rw [hsub q q₀]
  · have : Subsingleton Γ(E.subscheme, ⊤) :=
      (Module.rankAtStalk_eq_zero_iff_subsingleton (R := Γ(Spec (.of k), ⊤))).1
        (funext fun q => by rw [hsub q q₀]; exact h0)
    exact TAlbR8.idealSheafData_eq_top_of_subsingleton E this

end Rank

section Points

variable {S₀ : Scheme.{u}}

/-- The support of the ideal of the graph of a relative point is the image of the graph. -/
theorem coe_support_pointIdeal (X T : Over S₀) (x : T ⟶ X)
    [IsClosedImmersion (Stacks.Hilbert.pointGraph X T x)] :
    ((Stacks.Hilbert.pointIdeal X T x).support : Set _) =
      Set.range (Stacks.Hilbert.pointGraph X T x) := by
  rw [Stacks.Hilbert.pointIdeal, Scheme.Hom.support_ker,
    (Stacks.Hilbert.pointGraph X T x).isClosedEmbedding.isClosed_range.closure_eq]

/-- **Two relative points with distinct values have coprime graph ideals** (over a base `T` with
one point). -/
theorem pointIdeal_sup_eq_top (X T : Over S₀) [Subsingleton T.left] (x y : T ⟶ X)
    [IsClosedImmersion (Stacks.Hilbert.pointGraph X T x)]
    [IsClosedImmersion (Stacks.Hilbert.pointGraph X T y)]
    (hxy : ∀ a : T.left, x.left a ≠ y.left a) :
    Stacks.Hilbert.pointIdeal X T x ⊔ Stacks.Hilbert.pointIdeal X T y = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_sup]
  ext z
  simp only [TopologicalSpace.Closeds.coe_inf, Set.mem_inter_iff, TopologicalSpace.Closeds.coe_bot,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hy
  rw [coe_support_pointIdeal] at hx hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, hb⟩ := hy
  obtain rfl : b = a := Subsingleton.elim _ _
  apply hxy b
  have e1 := Stacks.Hilbert.pointGraph_comp_fst X T x
  have e2 := Stacks.Hilbert.pointGraph_comp_fst X T y
  rw [← e1, ← e2, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hb]

end Points

/-- A scheme isomorphic to an integral scheme is integral. -/
theorem isIntegral_of_iso' {A B : Scheme.{u}} (e : A ≅ B) [IsIntegral B] : IsIntegral A := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  exact ⟨e.hom.homeomorph.irreducibleSpace_iff.mpr inferInstance,
    isReduced_of_isOpenImmersion e.hom⟩

/-- The class of the pullback of an invertible module is the pullback of its class. -/
theorem picardClass_pullback_module' {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) (L : Y.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L)
    (hL' : Stacks.SheafOfModules.IsInvertible Y'.presheaf Y'.ringCatIsSheaf
      ((Scheme.Modules.pullback g).obj L)) :
    Y'.picardClass ((Scheme.Modules.pullback g).obj L) hL' =
      Stacks.Picard.schemePullbackClass g (Y.picardClass L hL) := by
  obtain ⟨e⟩ := Stacks.PicardCurve.nonempty_rep_picardClass_iso L hL
  obtain ⟨e'⟩ := Stacks.PicardCurve.nonempty_rep_schemePullbackClass_iso g (Y.picardClass L hL)
  exact ((Y'.picardClass_eq_iff _ _ hL'
    (Stacks.Picard.picardRepresentative Y'.toRingedSpace _).property).2
    ⟨(Scheme.Modules.pullback g).mapIso e.symm ≪≫ e'.symm⟩).trans
      (Stacks.Picard.classOf_picardRepresentative _ _)

section Theta

open RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

variable {K : Type u} [Field K]
  {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B] [IsCommMonObj B]
  (T : ThetaCurveGeom B)
  (S : BigFppfSite.{u}) (hX : S.Contains T.X)
  (hk : S.Contains (Spec (.of (AlgebraicClosure K)))) (f : S.obj hX ⟶ S.obj hk)
  (hf : S.inclusion.map f = T.incl ≫ B.hom)

/-- The restriction `D_b^* s₀` of `D^* s₀` to the fibre `X × {b}` over a rational point `b` of the
base (second factor), as a global section of `φ_b^* D^* L₀`, `φ_b = 1 × b`. -/
abbrev fibreSection (L₀ : B.left.Modules) (s₀ : Γ(L₀, ⊤)) (g : baseObj S hk ⟶ curveObj S hX hk f) :
    Γ((Scheme.Modules.pullback (baseChangeMap S hX hk f g)).obj
      ((Scheme.Modules.pullback (differenceMap T S hX hk f hf).left).obj L₀), ⊤) :=
  pullbackGlobalSections (baseChangeMap S hX hk f g) _
    (pullbackGlobalSections (differenceMap T S hX hk f hf).left L₀ s₀)

end Theta

/-- The pullback class of `L` along `ψ` is the Picard class of `ψ^* L` in the
`Scheme.Modules.pullback` spelling. -/
theorem pullbackPicardClass_eq_picardClass_pullback {X Y : Scheme.{u}} (ψ : X ⟶ Y)
    (L : Y.Modules) (hL : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L)
    (h' : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf
      ((Scheme.Modules.pullback ψ).obj L)) :
    Stacks.SheafOfModules.pullbackPicardClass ψ L hL =
      X.picardClass ((Scheme.Modules.pullback ψ).obj L) h' :=
  (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2
    ⟨((Stacks.ProjectiveBundleQuotients.pullbackIso ψ).app L).symm⟩

/-- `a + b + c - a - b = c` in an additive commutative group. -/
theorem add_add_sub_sub_cancel {G : Type*} [AddCommGroup G] (a b c : G) :
    a + b + c - a - b = c := by abel

section Fibre

open RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

variable {K : Type u} [Field K] [Fintype K]
  {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B] [IsCommMonObj B] [IsProper B.hom]
  (T : ThetaCurveGeom B)
  (S : BigFppfSite.{u}) (hX : S.Contains T.X)
  (hk : S.Contains (Spec (.of (AlgebraicClosure K)))) (f : S.obj hX ⟶ S.obj hk)
  (hf : S.inclusion.map f = T.incl ≫ B.hom)
  [IsCurve (AlgebraicClosure K) (S.inclusion.map f)]
  [GeometricallyIrreducible (S.inclusion.map f)] [Smooth (S.inclusion.map f)]
  [IsProper (S.inclusion.map f)] [IsProjectiveVariety (AlgebraicClosure K) (S.inclusion.map f)]

set_option maxHeartbeats 4000000 in
/-- **G2 on one rational fibre.** Let `b` be a rational point of `X` (the base, second factor)
with `b ≠ σ`, at which `D_b^* s₀ ≠ 0` (G2a at `b`). Assume the A1 theta data (`Θ = Z(s₀) = ι(X)`)
and G1′ (`deg (ι⁻¹)^* L₀ = 2`). Then the residual class `Q(D) − [Δ] − [{σ} × X]` restricts to
`0` on the fibre `X × {b}`. -/
theorem picardMap_residualClass_eq_zero [PreconnectedSpace B.left]
    (L₀ : B.left.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)
    (hinv : InvCurveDegreeTwo T S hX hk f hf L₀ hL)
    (s₀ : Γ(L₀, ⊤))
    (j : T.X ≅ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subscheme)
    (hj : T.incl = j.hom ≫ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subschemeι)
    (g : baseObj S hk ⟶ curveObj S hX hk f)
    (hgσ : ((Over.post (X := S.obj hk) S.inclusion).map g).left
        (IsLocalRing.closedPoint (AlgebraicClosure K)) ≠
      T.σ (IsLocalRing.closedPoint (AlgebraicClosure K)))
    (hne : fibreSection T S hX hk f hf L₀ s₀ g ≠ 0) :
    picardMap S hX hk f g (residualClass T S hX hk f hf L₀ hL) = 0 := by
  haveI hLi : SheafOfModules.IsInvertible B.left.sheaf.obj B.left.ringCatSheaf.property L₀ := hL
  haveI : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 L₀ := hL
  set φ := baseChangeMap S hX hk f g with hφ
  set Dm := (differenceMap T S hX hk f hf).left with hDm
  set M := (Scheme.Modules.pullback φ).obj ((Scheme.Modules.pullback Dm).obj L₀) with hM
  set t := fibreSection T S hX hk f hf L₀ s₀ g with ht
  -- `Y = X × {b}` is integral
  haveI : AlgebraicGeometry.IsIntegral T.X := T.isCurve.toIsVariety.toIsIntegral
  haveI : AlgebraicGeometry.IsIntegral (baseChange S hX hk f (baseObj S hk)) :=
    isIntegral_of_iso' (baseChangeBaseOverIso S hX hk f).symm
  -- `Z(D_b^* s₀)` is an effective Cartier divisor (G2a at `b`)
  haveI hZ : Stacks.Divisors.IsEffectiveCartierDivisor
      (Stacks.Divisors.zeroScheme _ M t) :=
    isEffectiveCartierDivisor_zeroScheme_of_ne_zero M t hne
  -- the class of the fibre of `Q(D)`
  have h1 : Stacks.SheafOfModules.IsInvertible (curveOver S hX hk f ⊗ curveOver S hX hk f).left.presheaf
      (curveOver S hX hk f ⊗ curveOver S hX hk f).left.ringCatIsSheaf
      ((Scheme.Modules.pullback Dm).obj L₀) :=
    Stacks.ProjectiveBundleQuotients.isInvertible_pullback_obj Dm L₀
  have h2 : Stacks.SheafOfModules.IsInvertible (baseChange S hX hk f (baseObj S hk)).presheaf
      (baseChange S hX hk f (baseObj S hk)).ringCatIsSheaf M :=
    Stacks.ProjectiveBundleQuotients.isInvertible_pullback_obj φ _
  have hQ : picardMap S hX hk f g (classQD T S hX hk f hf L₀ hL) =
      Stacks.Divisors.picardClass (Stacks.Divisors.zeroScheme _ M t) := by
    refine Eq.trans ?_ (picardClass_zeroScheme M h2 t).symm
    refine Eq.trans (congrArg (Stacks.Picard.schemePullbackClass φ)
      (pullbackPicardClass_eq_picardClass_pullback Dm L₀ hL h1)) ?_
    exact (picardClass_pullback_module' φ _ h1 h2).symm
  haveI := isRepresentable_picardFunctor_of_isSepClosed S hX hk f
  -- the fibres of `[Δ]` and of `[{σ} × X]` are the classes of the base-changed families
  set g' := (Over.post (X := S.obj hk) S.inclusion).map g with hg'
  set Db := Stacks.Hilbert.baseChange (curveOver S hX hk f) g' (diagonalFamily S hX hk f)
    with hDb
  set Dσ := Stacks.Hilbert.baseChange (curveOver S hX hk f) g'
    (constantFamily S hX hk f T.σ (hσf T S hX hk f hf)) with hDσ
  haveI hDbC := Db.isEffectiveCartierDivisor_ideal
  haveI hDσC := Dσ.isEffectiveCartierDivisor_ideal
  have hdiag : picardMap S hX hk f g (diagP T S hX hk f) = Stacks.Divisors.picardClass Db.ideal :=
    Stacks.Hilbert.HilbertFamily.schemePullbackClass_picardClass (diagonalFamily S hX hk f) Db φ rfl
  have hconst : picardMap S hX hk f g (constP T S hX hk f hf) =
      Stacks.Divisors.picardClass Dσ.ideal :=
    Stacks.Hilbert.HilbertFamily.schemePullbackClass_picardClass
      (constantFamily S hX hk f T.σ (hσf T S hX hk f hf)) Dσ φ rfl
  -- G2c: `Z(D_b^* s₀) ⊆ I_b · I_σ`
  have hle1 : Stacks.Divisors.zeroScheme _ M t ≤ Db.ideal := by
    refine le_trans (Stacks.Divisors.zeroScheme_pullback φ _ _).le ?_
    exact Scheme.IdealSheafData.comap_mono φ
      (zeroScheme_differenceMap_le_diagonal T S hX hk f hf L₀ s₀ j hj)
  have hle2 : Stacks.Divisors.zeroScheme _ M t ≤ Dσ.ideal := by
    refine le_trans (Stacks.Divisors.zeroScheme_pullback φ _ _).le ?_
    exact Scheme.IdealSheafData.comap_mono φ
      (zeroScheme_differenceMap_le_constant T S hX hk f hf L₀ s₀ j hj)
  have hsup : Db.ideal ⊔ Dσ.ideal = ⊤ := by
    haveI := Stacks.Hilbert.isClosedImmersion_pointGraph_of_isSeparated (curveOver S hX hk f)
      ((Over.post (X := S.obj hk) S.inclusion).obj (curveObj S hX hk f)) (𝟙 _)
    haveI := Stacks.Hilbert.isClosedImmersion_pointGraph_of_isSeparated (curveOver S hX hk f)
      ((Over.post (X := S.obj hk) S.inclusion).obj (curveObj S hX hk f))
      (constantPoint S hX hk f T.σ (hσf T S hX hk f hf))
    haveI := Stacks.Hilbert.isClosedImmersion_pointGraph_of_isSeparated (curveOver S hX hk f)
      ((Over.post (X := S.obj hk) S.inclusion).obj (baseObj S hk)) (g' ≫ 𝟙 _)
    haveI := Stacks.Hilbert.isClosedImmersion_pointGraph_of_isSeparated (curveOver S hX hk f)
      ((Over.post (X := S.obj hk) S.inclusion).obj (baseObj S hk))
      (g' ≫ constantPoint S hX hk f T.σ (hσf T S hX hk f hf))
    rw [show Db.ideal = _ from Stacks.Hilbert.pointIdeal_comap_familyBaseChangeMap
        (curveOver S hX hk f) g' (𝟙 _),
      show Dσ.ideal = _ from Stacks.Hilbert.pointIdeal_comap_familyBaseChangeMap
        (curveOver S hX hk f) g' (constantPoint S hX hk f T.σ (hσf T S hX hk f hf))]
    haveI : Subsingleton ((Over.post (X := S.obj hk) S.inclusion).obj (baseObj S hk)).left :=
      inferInstanceAs (Subsingleton (Spec (.of (AlgebraicClosure K))))
    refine pointIdeal_sup_eq_top _ _ _ _ fun a => ?_
    obtain rfl : a = IsLocalRing.closedPoint (AlgebraicClosure K) := Subsingleton.elim _ _
    haveI : Subsingleton (S.inclusion.obj (S.obj hk)) :=
      inferInstanceAs (Subsingleton (Spec (.of (AlgebraicClosure K))))
    have hfa : S.inclusion.map f (g'.left (IsLocalRing.closedPoint (AlgebraicClosure K))) =
        IsLocalRing.closedPoint (AlgebraicClosure K) := Subsingleton.elim _ _
    change g'.left _ ≠ T.σ (S.inclusion.map f (g'.left _))
    rw [hfa]
    exact hgσ
  have hle : Stacks.Divisors.zeroScheme _ M t ≤ Db.ideal * Dσ.ideal :=
    (le_inf hle1 hle2).trans (inf_le_mul_of_sup_eq_top _ _ hsup)
  obtain ⟨E, hE, hmul⟩ := exists_isEffectiveCartierDivisor_mul_eq_of_le (Db.ideal * Dσ.ideal) _
    inferInstance hZ hle
  haveI := hE
  have hm1 : Stacks.Divisors.IsEffectiveCartierDivisor (Db.ideal * Dσ.ideal) :=
    isEffectiveCartierDivisor_mul _ _ hDbC hDσC
  have hm2 : Stacks.Divisors.IsEffectiveCartierDivisor (Db.ideal * Dσ.ideal * E) :=
    isEffectiveCartierDivisor_mul _ _ hm1 hE
  -- the fibre of the residual class is `[𝒪(E)]`
  have hcl : picardMap S hX hk f g (residualClass T S hX hk f hf L₀ hL) =
      Stacks.Divisors.picardClass E := by
    have hsplit : picardMap S hX hk f g (residualClass T S hX hk f hf L₀ hL) =
        picardMap S hX hk f g (classQD T S hX hk f hf L₀ hL) -
          picardMap S hX hk f g (diagP T S hX hk f) - picardMap S hX hk f g (constP T S hX hk f hf) := by
      change picardMapHom S hX hk f g (classQD T S hX hk f hf L₀ hL - diagP T S hX hk f -
          constP T S hX hk f hf) = picardMapHom S hX hk f g (classQD T S hX hk f hf L₀ hL) -
          picardMapHom S hX hk f g (diagP T S hX hk f) -
            picardMapHom S hX hk f g (constP T S hX hk f hf)
      rw [map_sub, map_sub]
    have e1 : Stacks.Divisors.picardClass (Stacks.Divisors.zeroScheme _ M t) =
        @Stacks.Divisors.picardClass _ (Db.ideal * Dσ.ideal * E) hm2 :=
      @Stacks.Divisors.picardClass_congr _ _ _ hmul hZ hm2
    have e2 : @Stacks.Divisors.picardClass _ (Db.ideal * Dσ.ideal * E) hm2 =
        @Stacks.Divisors.picardClass _ (Db.ideal * Dσ.ideal) hm1 +
          @Stacks.Divisors.picardClass _ E hE :=
      @Stacks.Divisors.picardClass_mul _ _ _ hm1 hE
    have e3 : @Stacks.Divisors.picardClass _ (Db.ideal * Dσ.ideal) hm1 =
        @Stacks.Divisors.picardClass _ Db.ideal hDbC +
          @Stacks.Divisors.picardClass _ Dσ.ideal hDσC :=
      @Stacks.Divisors.picardClass_mul _ _ _ hDbC hDσC
    rw [hsplit, hQ, hdiag, hconst, e1, e2, e3]
    exact add_add_sub_sub_cancel _ _ _
  -- `E` has degree `0` (G1′), hence is empty
  have hdim : topologicalKrullDim (baseChange S hX hk f (baseObj S hk)) ≤ 1 := by
    rw [← IsHomeomorph.topologicalKrullDim_eq _
      (baseChangeBaseOverIso S hX hk f).hom.homeomorph.isHomeomorph]
    exact topologicalKrullDim_le_one_of_isCurve S hX hk f
  haveI : IsProper (pullback.snd (S.inclusion.map f) (S.inclusion.map (baseObj S hk).hom)) :=
    inferInstance
  obtain ⟨n, hn, hn0⟩ := @exists_rank_divisor (AlgebraicClosure K) _
    (baseChange S hX hk f (baseObj S hk))
    (pullback.snd (S.inclusion.map f) (S.inclusion.map (baseObj S hk).hom)) inferInstance hdim E hE
  let Efam : Stacks.Hilbert.HilbertFamily (Over.mk (S.inclusion.map f))
      (Over.mk (S.inclusion.map (baseObj S hk).hom)) n := ⟨E, hn⟩
  have h1 := curveFibreDegree_familyClass S hX hk f T.σ (hσf T S hX hk f hf) (baseObj S hk) Efam
    (IsLocalRing.closedPoint (AlgebraicClosure K))
  have h2 := hasDegreeZero_picardMap S hX hk f T.σ (hσf T S hX hk f hf) g
    (hasDegreeZero_residualClass T S hX hk f hf L₀ hL hinv)
  have h3 : curveFibreDegree S hX hk f T.σ (hσf T S hX hk f hf) (baseObj S hk)
      (toPicardFunctorHom S hX hk f _
        (picardMap S hX hk f g (residualClass T S hX hk f hf L₀ hL)))
      (IsLocalRing.closedPoint (AlgebraicClosure K)) = 0 := h2 _
  rw [hcl] at h3
  have hEf : Efam.picardClass = Stacks.Divisors.picardClass E := rfl
  rw [← hEf, h1] at h3
  have hE0 : E = ⊤ := hn0 (by exact_mod_cast h3)
  rw [hcl, Stacks.Divisors.picardClass_congr hE0, Stacks.Divisors.picardClass_top]
  rfl

end Fibre
/-- A section of a separated morphism is a closed immersion. -/
theorem isClosedImmersion_of_comp_eq_id' {A B : Scheme.{u}} (p : B ⟶ A) [IsSeparated p]
    (s : A ⟶ B) (h : s ≫ p = 𝟙 A) : IsClosedImmersion s := by
  have : IsClosedImmersion (s ≫ p) := by rw [h]; infer_instance
  exact IsClosedImmersion.of_comp s p

section Final

set_option maxHeartbeats 2000000

open RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

variable {K : Type u} [Field K] [Fintype K]
  {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B] [IsCommMonObj B]
  [AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) B]
  (T : ThetaCurveGeom B)
  (S : BigFppfSite.{u}) (hX : S.Contains T.X)
  (hk : S.Contains (Spec (.of (AlgebraicClosure K)))) (f : S.obj hX ⟶ S.obj hk)
  (hf : S.inclusion.map f = T.incl ≫ B.hom)

/-- **Leaf A10 from G1′ and generic nonvanishing (G2a).** With the A1 theta data
(`Θ = Z(s₀)`, `ι = X ≅ Z(s₀) ↪ B`), G1′ (`deg (ι⁻¹)^* L₀ = 2`) and G2a (there is a nonempty open
`U ⊆ X` such that for every rational `b ∈ U` the restriction `D_b^* s₀` of `D^* s₀` to the fibre
`X × {b}` is nonzero), the difference-map divisor identity `DifferenceMapDivisor` holds. -/
theorem differenceMapDivisor_of_invDegree_of_genericNonvanishing
    (L₀ : B.left.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)
    (s₀ : Γ(L₀, ⊤))
    (j : T.X ≅ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subscheme)
    (hj : T.incl = j.hom ≫ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subschemeι) :
    letI := isCurve_f T S hX hk f hf
    letI := geomIrred_f T S hX hk f hf
    letI := smooth_f T S hX hk f hf
    letI := proper_f T S hX hk f hf
    letI := projVar_f T S hX hk f hf
    InvCurveDegreeTwo T S hX hk f hf L₀ hL →
    (∃ U : Set ((Over.post (X := S.obj hk) S.inclusion).obj (curveObj S hX hk f)).left,
      IsOpen U ∧ U.Nonempty ∧ ∀ g : baseObj S hk ⟶ curveObj S hX hk f,
        ((Over.post (X := S.obj hk) S.inclusion).map g).left
            (IsLocalRing.closedPoint (AlgebraicClosure K)) ∈ U →
          fibreSection T S hX hk f hf L₀ s₀ g ≠ 0) →
    DifferenceMapDivisor T S hX hk f hf L₀ hL := by
  letI := isCurve_f T S hX hk f hf
  letI := geomIrred_f T S hX hk f hf
  letI := smooth_f T S hX hk f hf
  letI := proper_f T S hX hk f hf
  letI := projVar_f T S hX hk f hf
  rintro hinv ⟨U, hUo, hUn, hU⟩
  haveI : IsProper B.hom := inferInstance
  haveI : AlgebraicGeometry.IsIntegral B.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton B.hom
  haveI : AlgebraicGeometry.IsIntegral T.X := T.isCurve.toIsVariety.toIsIntegral
  -- the point `σ` is closed
  have hσc : IsClosed ({T.σ (IsLocalRing.closedPoint (AlgebraicClosure K))} : Set T.X) := by
    haveI : IsSeparated (S.inclusion.map f) := inferInstance
    haveI := isClosedImmersion_of_comp_eq_id' (S.inclusion.map f) T.σ (hσf T S hX hk f hf)
    convert T.σ.isClosedEmbedding.isClosed_range using 1
    ext x
    constructor
    · rintro rfl; exact ⟨_, rfl⟩
    · rintro ⟨a, rfl⟩
      rw [Subsingleton.elim a (IsLocalRing.closedPoint (AlgebraicClosure K))]
      rfl
  -- `X ≠ {σ}` because `X` has dimension one
  have hne : ({T.σ (IsLocalRing.closedPoint (AlgebraicClosure K))}ᶜ : Set T.X).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    haveI : Subsingleton T.X := ⟨fun x y => by
      have hx : x ∈ ({T.σ (IsLocalRing.closedPoint (AlgebraicClosure K))} : Set T.X) := h ▸ trivial
      have hy : y ∈ ({T.σ (IsLocalRing.closedPoint (AlgebraicClosure K))} : Set T.X) := h ▸ trivial
      rw [Set.mem_singleton_iff] at hx hy
      rw [hx, hy]⟩
    have h1 := (IsCurve.topologicalKrullDim_eq_one (k := AlgebraicClosure K)
      (f := S.inclusion.map f))
    have h0 := topologicalKrullDim_zero_of_discreteTopology T.X
    have h1' : topologicalKrullDim T.X = 1 := h1
    rw [h1'] at h0
    have h' : ((1 : ℕ) : WithBot ℕ∞) ≤ ((0 : ℕ) : WithBot ℕ∞) := h0
    norm_cast at h'
  have hU' : IsOpen (U ∩ {T.σ (IsLocalRing.closedPoint (AlgebraicClosure K))}ᶜ) :=
    hUo.inter hσc.isOpen_compl
  haveI : IrreducibleSpace T.X := inferInstance
  haveI : PreirreducibleSpace
      ((Over.post (X := S.obj hk) S.inclusion).obj (curveObj S hX hk f)).left :=
    inferInstanceAs (PreirreducibleSpace T.X)
  have hUn' : (U ∩ {T.σ (IsLocalRing.closedPoint (AlgebraicClosure K))}ᶜ).Nonempty :=
    nonempty_preirreducible_inter hUo hσc.isOpen_compl hUn hne
  refine TAlbR8.differenceMapDivisor_of_points_mem T S hX hk f hf L₀ hL _ hU' hUn'
    (fun g hg => ?_)
  exact picardMap_residualClass_eq_zero T S hX hk f hf L₀ hL hinv s₀ j hj g hg.2
    (hU g hg.1)

end Final

end RamanujanWeil.Arith.TAlbR9
