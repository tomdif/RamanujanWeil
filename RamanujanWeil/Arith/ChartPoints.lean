import RamanujanWeil.Arith.ChartBaseChangeScheme
import RamanujanWeil.Arith.ChartDedekind

/-!
# The kernel of the point `L[W_L] → L` attached to `ψ : K[W] → L`

For a `K`-algebra map `ψ : K[W] → L`, with `x₀ = ψ(X)`, `y₀ = ψ(Y)`, the extension
`extendHom ψ : L[W_L] → L` has kernel `⟨X − x₀, Y − y₀⟩ = XYIdeal`, and `(x₀, y₀)` lies on `W_L`.
This identifies the chart point of a section with the ideal used by Mathlib's `Point.toClass`.
-/

universe u

open AlgebraicGeometry Polynomial WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open RamanujanWeil.ChartBaseChange RamanujanWeil.ChartDedekind
open scoped nonZeroDivisors

namespace RamanujanWeil.ChartPoints

variable {K : Type u} [Field K] (W : WeierstrassCurve K) (L : Type u) [Field L] [Algebra K L]
  (ψ : W.toAffine.CoordinateRing →ₐ[K] L)

/-- `x₀ = ψ(X)`. -/
noncomputable abbrev x₀ : L := ψ (AdjoinRoot.of _ Polynomial.X)

/-- `y₀ = ψ(Y)`. -/
noncomputable abbrev y₀ : L := ψ (AdjoinRoot.root _)

lemma extendHom_xX : extendHom W L ψ (xX (W.baseChange L).toAffine) = x₀ W L ψ := by
  have h : xX (W.baseChange L).toAffine =
      coordinateRingTensorEquiv' W L (AdjoinRoot.of _ Polynomial.X ⊗ₜ (1 : L)) := by
    rw [coordinateRingTensorEquiv'_of, Polynomial.map_X]
    rfl
  rw [h]
  change (Algebra.TensorProduct.productMap ψ ((Algebra.ofId L L).restrictScalars K))
    ((coordinateRingTensorEquiv' W L).symm (coordinateRingTensorEquiv' W L _)) = _
  rw [RingEquiv.symm_apply_apply]
  simp

lemma extendHom_yY : extendHom W L ψ (yY (W.baseChange L).toAffine) = y₀ W L ψ := by
  have h : yY (W.baseChange L).toAffine =
      coordinateRingTensorEquiv' W L (AdjoinRoot.root _ ⊗ₜ (1 : L)) := by
    rw [coordinateRingTensorEquiv'_root]
    rfl
  rw [h]
  change (Algebra.TensorProduct.productMap ψ ((Algebra.ofId L L).restrictScalars K))
    ((coordinateRingTensorEquiv' W L).symm (coordinateRingTensorEquiv' W L _)) = _
  rw [RingEquiv.symm_apply_apply]
  simp

lemma extendHom_algebraMap' (c : L) : extendHom W L ψ (algebraMap L _ c) = c :=
  extendHom_algebraMap W L ψ c

/-- **`(ψ(X), ψ(Y))` lies on `W_L`.** -/
theorem equation_x₀_y₀ : (W.baseChange L).toAffine.Equation (x₀ W L ψ) (y₀ W L ψ) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  have h := congrArg (extendHom W L ψ) (relation (W.baseChange L).toAffine)
  simp only [map_sub, map_add, map_mul, map_pow, map_zero, extendHom_xX, extendHom_yY,
    extendHom_algebraMap'] at h
  linear_combination h

/-- **The kernel of the extended point is `⟨X − x₀, Y − y₀⟩`.** -/
theorem ker_extendHom :
    RingHom.ker (extendHom W L ψ) =
      XYIdeal (W.baseChange L).toAffine (x₀ W L ψ) (C (y₀ W L ψ)) := by
  have hle : XYIdeal (W.baseChange L).toAffine (x₀ W L ψ) (C (y₀ W L ψ)) ≤
      RingHom.ker (extendHom W L ψ) := by
    refine Ideal.span_le.2 ?_
    rintro z (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, XClass_eq, map_sub, extendHom_xX,
        extendHom_algebraMap', sub_self]
    · rw [SetLike.mem_coe, RingHom.mem_ker, YClass_eq, map_sub, extendHom_yY,
        extendHom_algebraMap', sub_self]
  exact ((XYIdeal_isMaximal (equation_x₀_y₀ W L ψ)).eq_of_le
    (RingHom.ker_ne_top _) hle).symm

section ToClass

variable {F : Type u} [Field F] [DecidableEq F] {V : WeierstrassCurve.Affine F}

lemma XYIdeal_mem_nonZeroDivisors [IsDedekindDomain V.CoordinateRing] {x y : F}
    (h : V.Nonsingular x y) : XYIdeal V x (C y) ∈ (Ideal V.CoordinateRing)⁰ :=
  mem_nonZeroDivisors_of_ne_zero (by
    intro h0
    have := (XYIdeal' h).ne_zero
    rw [XYIdeal'_eq, h0] at this
    exact this (by simp))

/-- **`Point.toClass` of an affine point is the class of its maximal ideal.** -/
theorem toClass_some_eq_mk0 [IsDedekindDomain V.CoordinateRing] {x y : F} (h : V.Nonsingular x y) :
    Point.toClass (W := V) (Point.some _ _ h) =
      Additive.ofMul (ClassGroup.mk0 ⟨XYIdeal V x (C y), XYIdeal_mem_nonZeroDivisors h⟩) := by
  rw [Point.toClass_some, ← ClassGroup.mk_mk0 V.FunctionField]
  have hu : XYIdeal' h = FractionalIdeal.mk0 V.FunctionField
      ⟨XYIdeal V x (C y), XYIdeal_mem_nonZeroDivisors h⟩ :=
    Units.ext (by rw [XYIdeal'_eq, FractionalIdeal.coe_mk0])
  rw [hu]
  rfl

end ToClass

section NotField

variable {F : Type u} [Field F] [IsAlgClosed F] (V : WeierstrassCurve.Affine F)

/-- Over an algebraically closed field the curve has an affine point with `x = 0`. -/
lemma exists_equation_zero : ∃ y : F, V.Equation 0 y := by
  have hdeg : (X ^ 2 + C V.a₃ * X - C V.a₆ : F[X]).natDegree = 2 := by compute_degree!
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ 2 + C V.a₃ * X - C V.a₆ : F[X])
    (by rw [Polynomial.degree_eq_natDegree (by intro h; rw [h] at hdeg; simp at hdeg), hdeg]; simp)
  refine ⟨y, ?_⟩
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [Polynomial.IsRoot, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hy
  linear_combination hy

/-- **The affine coordinate ring is not a field.** -/
theorem not_isField_coordinateRing : ¬ IsField V.CoordinateRing := by
  intro hF
  obtain ⟨y, hy⟩ := exists_equation_zero V
  have hmax := XYIdeal_isMaximal hy
  have hbot : XYIdeal V 0 (C y) = ⊥ := by
    letI := hF.toField
    exact (Ideal.eq_bot_or_top _).resolve_right hmax.ne_top
  have hx : XClass V 0 ∈ XYIdeal V 0 (C y) := Ideal.subset_span (by simp)
  rw [hbot, Ideal.mem_bot] at hx
  exact XClass_ne_zero 0 hx

end NotField

section SpecPoint

/-- **The point of `Spec A` under a field point `A → L` is the kernel.** -/
lemma specMap_closedPoint_asIdeal {A L : Type u} [CommRing A] [Field L] (φ : A →+* L) :
    ((Spec.map (CommRingCat.ofHom φ)).base (IsLocalRing.closedPoint L)).asIdeal =
      RingHom.ker φ := by
  rw [Spec.map_base]
  change Ideal.comap φ (IsLocalRing.maximalIdeal L) = _
  rw [IsLocalRing.maximalIdeal_eq_bot, RingHom.ker_eq_comap_bot]

end SpecPoint

end RamanujanWeil.ChartPoints
