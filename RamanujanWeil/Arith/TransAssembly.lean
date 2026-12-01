import RamanujanWeil.Arith.TransMain
import RamanujanWeil.Arith.ChartIdentity

/-!
# Geometric translation = algebraic translation on functions (bridge B2, assembly)

For `P = −(x₀, y₀)`, the pullback along the geometric translation `τ_P = transE P` of `E_W`
agrees, through `Ψ : k̄(W) ≃ k̄(E_W)`, with the algebraic translation `trans W P` on regular
functions (`pullback_transE_Ψ_alg`): both have value `r(Z + P)` at every affine `Z` with
`x(Z) ≠ x₀`, and the identity principle on the Dedekind chart `Spec k̄[W]` concludes.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WeierstrassCurve
  WeierstrassCurve.Affine Polynomial Order

noncomputable section

namespace RamanujanWeil.ValGeo

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

lemma ord_nonneg_pow {x : X} {α : X.functionField} (hα : α = 0 ∨ 0 ≤ X.ord α x) (n : ℕ) :
    α ^ n = 0 ∨ 0 ≤ X.ord (α ^ n) x := by
  by_cases hα0 : α = 0
  · cases n with
    | zero => right; rw [pow_zero, Stacks.BombieriStepanov.scheme_ord_one]
    | succ n => left; rw [hα0, zero_pow (Nat.succ_ne_zero n)]
  right
  have hα' : 0 ≤ X.ord α x := hα.resolve_left hα0
  induction n with
  | zero => rw [pow_zero, Stacks.BombieriStepanov.scheme_ord_one]
  | succ n ih => rw [pow_succ, Scheme.ord_mul (pow_ne_zero _ hα0) hα0]; omega

theorem HasValAt.pow {x : X} [IsDiscreteValuationRing (X.presheaf.stalk x)]
    {a α : X.functionField} (ha : HasValAt x a α) (hα : α = 0 ∨ 0 ≤ X.ord α x) (n : ℕ) :
    HasValAt x (a ^ n) (α ^ n) := by
  induction n with
  | zero => exact Or.inl (by rw [pow_zero, pow_zero])
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul ha (ord_nonneg_pow hα n) hα

end RamanujanWeil.ValGeo

namespace RamanujanWeil.ChartOrder

variable {R : Type u} [CommRing R] [IsDedekindDomain R] [Nonempty (⊤ : (Spec (.of R)).Opens)]

theorem eq_of_exists_hasValAt {S : Set (Spec (.of R))} (hS : S.Infinite)
    (hS0 : ∀ x ∈ S, x.asIdeal ≠ ⊥) {f g : (Spec (.of R)).functionField}
    (h : ∀ x ∈ S, ∃ c, ValGeo.HasValAt x f c ∧ ValGeo.HasValAt x g c) : f = g := by
  classical
  refine eq_of_hasValAt_infinite' hS hS0
    (fun x => if hx : x ∈ S then (h x hx).choose else 0) (fun x hx => ?_) (fun x hx => ?_)
  · rw [dif_pos hx]
    exact (h x hx).choose_spec.1
  · rw [dif_pos hx]
    exact (h x hx).choose_spec.2

end RamanujanWeil.ChartOrder

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open RamanujanWeil.Ihara RamanujanWeil.ChartBaseChange RamanujanWeil.ChartPoints
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.ValGeo
open RamanujanWeil.ChartOrder
open scoped Classical

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]

instance nonempty_top_Ew : Nonempty (⊤ : (Jac.Ew W₀).Opens) := ⟨⟨genericPoint _, trivial⟩⟩

/-- `f^*` of a global germ (top version). -/
lemma dffm_germ_top {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    [Nonempty (⊤ : X.Opens)] [Nonempty (⊤ : Y.Opens)] (s : Γ(Y, ⊤)) :
    dominantFunctionFieldMap f ((Y.germToFunctionField ⊤).hom s) =
      (X.germToFunctionField ⊤).hom (f.appTop.hom s) := by
  obtain ⟨y⟩ : Nonempty X := ⟨genericPoint X⟩
  have h2 : f.appLE ⊤ ⊤ le_top = f.appTop := Scheme.Hom.appLE_eq_app f (U := ⊤)
  have h3 := dominantFunctionFieldMap_germToFunctionField_of_mem f y ⊤ trivial ⊤ trivial le_top s
  rwa [h2] at h3

/-- Constants of `k̄(E_W)`: pulled back from `Spec k̄`. -/
def cE (c : AlgebraicClosure K) : (Jac.Ew W₀).functionField :=
  ((Jac.Ew W₀).germToFunctionField ⊤).hom
    ((Jac.gw W₀).appTop.hom ((Scheme.ΓSpecIso (.of (AlgebraicClosure K))).inv.hom c))

/-- Automorphisms over `k̄` fix constants. -/
lemma dffm_cE (τ : Jac.Ew W₀ ⟶ Jac.Ew W₀) [IsDominant τ] (hτ : τ ≫ Jac.gw W₀ = Jac.gw W₀)
    (c : AlgebraicClosure K) : dominantFunctionFieldMap τ (cE W₀ c) = cE W₀ c := by
  unfold cE
  rw [dffm_germ_top]
  congr 1
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hτ]

lemma Φ_cE (c : AlgebraicClosure K) :
    Φ W₀ (cE W₀ c) = gl (R := RC W₀) (algebraMap (AlgebraicClosure K) (RC W₀) c) := by
  change dominantFunctionFieldMap (jC W₀) _ = _
  unfold cE
  rw [dffm_germ_top]
  have h : jC W₀ ≫ Jac.gw W₀ =
      Spec.map (CommRingCat.ofHom (algebraMap (AlgebraicClosure K) (RC W₀))) :=
    chartL_snd W₀ (AlgebraicClosure K)
  have e : (jC W₀).appTop.hom ((Jac.gw W₀).appTop.hom
      ((Scheme.ΓSpecIso (.of (AlgebraicClosure K))).inv.hom c)) =
      (jC W₀ ≫ Jac.gw W₀).appTop.hom ((Scheme.ΓSpecIso (.of (AlgebraicClosure K))).inv.hom c) := by
    rw [Scheme.Hom.comp_appTop]
    rfl
  have h2 : (Spec.map (CommRingCat.ofHom (algebraMap (AlgebraicClosure K) (RC W₀)))).appTop.hom
      ((Scheme.ΓSpecIso (.of (AlgebraicClosure K))).inv.hom c) =
      (Scheme.ΓSpecIso (.of (RC W₀))).inv.hom (algebraMap (AlgebraicClosure K) (RC W₀) c) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap (AlgebraicClosure K) (RC W₀)))) c).symm
  rw [e, h, h2]

lemma Ψ_const (c : AlgebraicClosure K) :
    Ψ W₀ (algebraMap (AlgebraicClosure K) (Kf (Wbar W₀)) c) = cE W₀ c := by
  apply (Φ W₀).injective
  rw [Φ_Ψ, Φ_cE, ← ιK_algebraMap (Wbar W₀), Θ_algebraMap]
  rfl

lemma Θ_const (c : AlgebraicClosure K) :
    Θ W₀ (algebraMap (AlgebraicClosure K) (Kf (Wbar W₀)) c) =
      gl (R := RC W₀) (algebraMap (AlgebraicClosure K) (RC W₀) c) := by
  rw [← ιK_algebraMap (Wbar W₀), Θ_algebraMap]
  rfl

/-! ### Values on the chart -/

variable {W₀}

set_option linter.unusedSectionVars false

lemma ne_bot_of_XY {y : Spec (.of (RC W₀))} {x₁ y₁ : AlgebraicClosure K}
    (hyI : y.asIdeal = CoordinateRing.XYIdeal ((Wbar W₀)⁄(AlgebraicClosure K)) x₁ (C y₁)) :
    y.asIdeal ≠ ⊥ := by
  intro h0
  have hx : CoordinateRing.XClass ((Wbar W₀)⁄(AlgebraicClosure K)) x₁ ∈ y.asIdeal := by
    rw [hyI]
    exact Ideal.subset_span (Set.mem_insert _ _)
  rw [h0] at hx
  exact CoordinateRing.XClass_ne_zero x₁ hx

lemma hasValAt_gl {y : Spec (.of (RC W₀))} {x₁ y₁ : AlgebraicClosure K}
    (hns' : ((Wbar W₀)⁄(AlgebraicClosure K)).Nonsingular x₁ y₁)
    (hyI : y.asIdeal = CoordinateRing.XYIdeal ((Wbar W₀)⁄(AlgebraicClosure K)) x₁ (C y₁))
    (r : Rg (Wbar W₀)) :
    HasValAt y (gl (R := RC W₀) r) (gl (R := RC W₀) (algebraMap (AlgebraicClosure K) (RC W₀)
      (evPt (Wbar W₀) (Point.some _ _ hns') (Point.some_ne_zero hns') r))) := by
  have hne := ne_bot_of_XY hyI
  refine hasValAt_of_sub_mem y hne (RamanujanWeil.ChartClassGroup.coheight_eq_one y hne) _ _ ?_
  rw [hyI, ← ker_evPt W₀ hns']
  have key : evPt (Wbar W₀) (Point.some _ _ hns') (Point.some_ne_zero hns')
      (r - algebraMap (AlgebraicClosure K) (Rg (Wbar W₀))
        (evPt (Wbar W₀) (Point.some _ _ hns') (Point.some_ne_zero hns') r)) = 0 := by
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  exact (RingHom.mem_ker).2 key

lemma ord_gl_const {y : Spec (.of (RC W₀))} (hy : y.asIdeal ≠ ⊥) {c : AlgebraicClosure K}
    (hc : c ≠ 0) :
    (Spec (.of (RC W₀))).ord (gl (R := RC W₀) (algebraMap (AlgebraicClosure K) (RC W₀) c)) y = 0 :=
  ord_gl_eq_zero y hy _ fun h => y.2.ne_top
    (Ideal.eq_top_of_isUnit_mem _ h ((isUnit_iff_ne_zero.2 hc).map _))

lemma gl_const_ne_zero {c : AlgebraicClosure K} (hc : c ≠ 0) :
    gl (R := RC W₀) (algebraMap (AlgebraicClosure K) (RC W₀) c) ≠ 0 :=
  gl_ne_zero ((map_ne_zero_iff _ (algebraMap (AlgebraicClosure K) (RC W₀)).injective).2 hc)

lemma ord_gl_const' {y : Spec (.of (RC W₀))} (hy : y.asIdeal ≠ ⊥) (c : AlgebraicClosure K) :
    gl (R := RC W₀) (algebraMap (AlgebraicClosure K) (RC W₀) c) = 0 ∨
      0 ≤ (Spec (.of (RC W₀))).ord (gl (R := RC W₀) (algebraMap (AlgebraicClosure K) (RC W₀) c)) y := by
  by_cases hc : c = 0
  · left
    rw [hc, map_zero]
    simp [gl]
  · right
    rw [ord_gl_const hy hc]

lemma gl_const_mul (a b : AlgebraicClosure K) :
    gl (R := RC W₀) (algebraMap (AlgebraicClosure K) (RC W₀) (a * b)) =
      gl (R := RC W₀) (algebraMap (AlgebraicClosure K) (RC W₀) a) *
        gl (R := RC W₀) (algebraMap (AlgebraicClosure K) (RC W₀) b) := by
  simp only [gl, map_mul]

lemma gl_const_pow (a : AlgebraicClosure K) (n : ℕ) :
    gl (R := RC W₀) (algebraMap (AlgebraicClosure K) (RC W₀) (a ^ n)) =
      gl (R := RC W₀) (algebraMap (AlgebraicClosure K) (RC W₀) a) ^ n := by
  simp only [gl, map_pow]

/-- **Algebraic values give geometric values on the chart.** -/
theorem hasValAt_of_hasVal {y : Spec (.of (RC W₀))} {x₀ x₁ y₁ : AlgebraicClosure K}
    (hns' : ((Wbar W₀)⁄(AlgebraicClosure K)).Nonsingular x₁ y₁)
    (hyI : y.asIdeal = CoordinateRing.XYIdeal ((Wbar W₀)⁄(AlgebraicClosure K)) x₁ (C y₁))
    (hx : x₁ ≠ x₀) {u : Kf (Wbar W₀)} {c : AlgebraicClosure K}
    (hu : HasVal (Wbar W₀) x₀ (Point.some _ _ hns') (Point.some_ne_zero hns') u c) :
    HasValAt y (Θ W₀ u) (Θ W₀ (algebraMap (AlgebraicClosure K) (Kf (Wbar W₀)) c)) := by
  have hne := ne_bot_of_XY hyI
  have : IsDiscreteValuationRing ((Spec (.of (RC W₀))).presheaf.stalk y) := isDVR_stalk y hne
  obtain ⟨k, s, hs, hev⟩ := hu
  set δ : AlgebraicClosure K := x₁ - x₀
  have hδ : δ ≠ 0 := sub_ne_zero.2 hx
  -- `d = x − x₀` has value `δ`
  have hd := hasValAt_gl hns' hyI (dR (Wbar W₀) x₀)
  rw [evPt_dR] at hd
  change HasValAt y _ (gl (R := RC W₀) (algebraMap (AlgebraicClosure K) (RC W₀) δ)) at hd
  set g : (Spec (.of (RC W₀))).functionField := gl (R := RC W₀) (dR (Wbar W₀) x₀)
  have hg : Θ W₀ (algebraMap (Rg (Wbar W₀)) (Kf (Wbar W₀)) (dR (Wbar W₀) x₀)) = g :=
    Θ_algebraMap W₀ _
  have hg0 : g ≠ 0 := by
    rw [← hg]
    exact (_root_.map_ne_zero _).2 (ιK_dR_ne_zero (Wbar W₀) x₀)
  -- `s` has value `δ^k c`
  have hsv := hasValAt_gl hns' hyI s
  rw [hev] at hsv
  change HasValAt y _ (gl (R := RC W₀) (algebraMap (AlgebraicClosure K) (RC W₀) (δ ^ k * c)))
    at hsv
  -- `Θ u = gl s * (g^k)⁻¹`
  have hΘs := congrArg (Θ W₀) hs
  rw [map_mul, map_pow, hg, Θ_algebraMap] at hΘs
  have hu : Θ W₀ u = gl (R := RC W₀) s * (g ^ k)⁻¹ := by
    rw [hΘs]
    field_simp
  rw [hu, Θ_const]
  have hδc := ord_gl_const hne hδ
  have hgk : HasValAt y (g ^ k) (gl (R := RC W₀) (algebraMap (AlgebraicClosure K) (RC W₀) δ) ^ k) :=
    hd.pow (Or.inr hδc.ge) k
  have hδk0 : gl (R := RC W₀) (algebraMap (AlgebraicClosure K) (RC W₀) δ) ^ k ≠ 0 :=
    pow_ne_zero _ (gl_const_ne_zero hδ)
  have hδko : (Spec (.of (RC W₀))).ord
      (gl (R := RC W₀) (algebraMap (AlgebraicClosure K) (RC W₀) δ) ^ k) y = 0 := by
    rw [← gl_const_pow, ord_gl_const hne (pow_ne_zero _ hδ)]
  have hinv := hgk.inv hδk0 hδko
  have hprod := hsv.mul hinv (ord_gl_const' hne _) (Or.inr (by
    have := Scheme.ord_mul (x := y) hδk0 (inv_ne_zero hδk0)
    rw [mul_inv_cancel₀ hδk0, Stacks.BombieriStepanov.scheme_ord_one, hδko] at this
    omega))
  rwa [gl_const_mul, gl_const_pow, mul_comm (_ ^ k), mul_assoc, mul_inv_cancel₀ hδk0,
    mul_one] at hprod

/-! ### The main comparison -/

variable (W₀)

lemma sec_w (S : Jac.JacSite W₀) (z : Sec W₀ S) :
    (z.left : Spec (.of (AlgebraicClosure K)) ⟶ Jac.Ew W₀) ≫ Jac.gw W₀ = 𝟙 _ := by
  have h0 := Over.w z
  simp at h0
  exact h0

lemma exists_y (x₁ : AlgebraicClosure K) :
    ∃ y₁, ((Wbar W₀)⁄(AlgebraicClosure K)).Nonsingular x₁ y₁ := by
  set A : AlgebraicClosure K := ((Wbar W₀)⁄(AlgebraicClosure K)).a₁ * x₁ +
    ((Wbar W₀)⁄(AlgebraicClosure K)).a₃
  set B : AlgebraicClosure K := x₁ ^ 3 + ((Wbar W₀)⁄(AlgebraicClosure K)).a₂ * x₁ ^ 2 +
    ((Wbar W₀)⁄(AlgebraicClosure K)).a₄ * x₁ + ((Wbar W₀)⁄(AlgebraicClosure K)).a₆
  have hq : (Polynomial.X ^ 2 + C A * Polynomial.X - C B : (AlgebraicClosure K)[X]).degree ≠ 0 := by
    rw [show (Polynomial.X ^ 2 + C A * Polynomial.X - C B : (AlgebraicClosure K)[X]) = Polynomial.X ^ 2 + (C A * Polynomial.X - C B) by ring]
    rw [degree_add_eq_left_of_degree_lt]
    · simp
    · rw [degree_X_pow]
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (degree_C_mul_X_le A).trans_lt (by norm_num)
      · exact (degree_C_le).trans_lt (by norm_num)
  obtain ⟨y₁, hy₁⟩ := IsAlgClosed.exists_root _ hq
  have heq : ((Wbar W₀)⁄(AlgebraicClosure K)).Equation x₁ y₁ := by
    rw [Affine.equation_iff]
    simp only [IsRoot.def, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hy₁
    simp only [A, B] at hy₁
    linear_combination hy₁
  exact ⟨y₁, (equation_iff_nonsingular).1 heq⟩

/-- The chart point over `x₁`. -/
def yOf (x₁ : AlgebraicClosure K) : Spec (.of (RC W₀)) :=
  (⟨CoordinateRing.XYIdeal ((Wbar W₀)⁄(AlgebraicClosure K)) x₁ (C (exists_y W₀ x₁).choose),
    (RamanujanWeil.ChartDedekind.XYIdeal_isMaximal (exists_y W₀ x₁).choose_spec.1).isPrime⟩ :
    PrimeSpectrum (RC W₀))

lemma yOf_asIdeal (x₁ : AlgebraicClosure K) : (yOf W₀ x₁).asIdeal =
    CoordinateRing.XYIdeal ((Wbar W₀)⁄(AlgebraicClosure K)) x₁ (C (exists_y W₀ x₁).choose) :=
  rfl

lemma yOf_injective : Function.Injective (yOf W₀) := by
  intro a b hab
  have hns := (exists_y W₀ b).choose_spec
  have hI := congrArg PrimeSpectrum.asIdeal hab
  rw [yOf_asIdeal, yOf_asIdeal, ← ker_evPt W₀ hns] at hI
  have hx : CoordinateRing.XClass ((Wbar W₀)⁄(AlgebraicClosure K)) a ∈
      CoordinateRing.XYIdeal ((Wbar W₀)⁄(AlgebraicClosure K)) a
        (C (exists_y W₀ a).choose) := Ideal.subset_span (Set.mem_insert _ _)
  rw [hI] at hx
  have key := (RingHom.mem_ker).1 hx
  rw [RamanujanWeil.ChartDedekind.XClass_eq, map_sub, AlgHom.commutes] at key
  erw [evPt_xR (Wbar W₀) (Point.some _ _ hns) (Point.some_ne_zero hns)] at key
  exact (sub_eq_zero.1 key).symm

instance isIso_transE_left (S : Jac.JacSite W₀) (P : ((Wbar W₀)⁄(AlgebraicClosure K)).Point) :
    IsIso (transE W₀ S P).left := by
  have : IsIso (transE W₀ S P) := by unfold transE; infer_instance
  exact (inferInstance : IsIso ((Over.forget _).map (transE W₀ S P)))

instance isDominant_transE_left (S : Jac.JacSite W₀)
    (P : ((Wbar W₀)⁄(AlgebraicClosure K)).Point) : IsDominant (transE W₀ S P).left :=
  ⟨((transE W₀ S P).left.isOpenEmbedding.isOpen_range).dense (Set.range_nonempty _)⟩

instance isIso_τ (S : Jac.JacSite W₀) (P : ((Wbar W₀)⁄(AlgebraicClosure K)).Point) :
    IsIso (X := Jac.Ew W₀) (Y := Jac.Ew W₀) ((transE W₀ S P).left : Jac.Ew W₀ ⟶ Jac.Ew W₀) :=
  isIso_transE_left W₀ S P

instance isDominant_τ (S : Jac.JacSite W₀) (P : ((Wbar W₀)⁄(AlgebraicClosure K)).Point) :
    IsDominant (X := Jac.Ew W₀) (Y := Jac.Ew W₀) ((transE W₀ S P).left : Jac.Ew W₀ ⟶ Jac.Ew W₀) :=
  ⟨(((transE W₀ S P).left : Jac.Ew W₀ ⟶ Jac.Ew W₀).isOpenEmbedding.isOpen_range).dense
    (Set.range_nonempty _)⟩

theorem HasValAt_pullback' {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y]
    [IsLocallyNoetherian Y] (i : Y ⟶ X)
    [IsOpenImmersion i] [IsDominant i] {y : Y} {x : X} (hx : i.base y = x) {f c : X.functionField}
    (h : HasValAt x f c) :
    HasValAt y (dominantFunctionFieldMap i f) (dominantFunctionFieldMap i c) :=
  HasValAt.pullback i (hx ▸ h)

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge
