import RamanujanWeil.Arith.PoleBoundCurve

/-!
# Uniqueness of the degree-two function field on a genus-2 curve

Let `C` be a smooth proper curve of genus `2` over an algebraically closed field `Ω`, with function
field `F`. If `x, x' ∈ F` are transcendental with `[F : Ω(x)] ≤ 2` and `[F : Ω(x')] ≤ 2`, then
`x' ∈ Ω(x)` (`mem_adjoin_of_finrank_le_two`).

Proof (no duality). The pole divisors `D = (x)_∞`, `D' = (x')_∞` are effective of degree
`≤ 2` (the pole bound, `PoleBound.sum_ord_le_finrank`, applied to `x⁻¹`). Pad `D + D'` to a
divisor `E` of degree `4 ≥ 2g − 1`; by Riemann–Roch `dim L(E) = 4 + 1 − 2 = 3`. The four functions
`1, x, x', x x'` lie in `L(E)`, so `a + b x + c x' + d x x' = 0` nontrivially, and
`x' = −(a + b x)/(c + d x) ∈ Ω(x)` (`c + d x ≠ 0` since `x` is transcendental).
-/

universe u

open AlgebraicGeometry IntermediateField Stacks.Zeta RamanujanWeil.PoleBound Polynomial

namespace RamanujanWeil.HypUnique

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {C : Scheme.{u}} (g : C ⟶ Spec (.of Ω))
  [IsProper g] [Smooth g] [IsCurve Ω g] [IsLocallyNoetherian C]

open scoped Classical in
/-- The pole divisor `(f)_∞ = Σ max(0, −ord_P f) P`. -/
noncomputable def poleDiv (f : C.functionField) : ClosedPoint C →₀ ℤ :=
  if hf : f = 0 then 0 else
    Finsupp.ofSupportFinite (fun P => max 0 (-C.ord f P.1))
      ((finite_setOf_ord_ne_zero g hf).subset fun P hP => by
        simp only [Set.mem_ofPred_eq, Function.mem_support] at hP ⊢
        omega)

lemma poleDiv_apply {f : C.functionField} (hf : f ≠ 0) (P : ClosedPoint C) :
    poleDiv g f P = max 0 (-C.ord f P.1) := by
  classical
  simp only [poleDiv, hf, dite_false]
  rfl

lemma poleDiv_nonneg (f : C.functionField) (P : ClosedPoint C) : 0 ≤ poleDiv g f P := by
  classical
  by_cases hf : f = 0
  · simp [poleDiv, hf]
  · rw [poleDiv_apply g hf]
    exact le_max_left _ _

lemma mem_rrSpace_poleDiv (f : C.functionField) :
    letI := ffAlg g
    f ∈ rrSpace g (poleDiv g f) := by
  by_cases hf : f = 0
  · exact Or.inl hf
  refine Or.inr fun P => ?_
  rw [poleDiv_apply g hf]
  have := le_max_right 0 (-C.ord f P.1)
  omega

lemma one_mem_rrSpace {D : ClosedPoint C →₀ ℤ} (hD : 0 ≤ D) :
    letI := ffAlg g
    (1 : C.functionField) ∈ rrSpace g D := by
  refine Or.inr fun P => ?_
  rw [Stacks.BombieriStepanov.scheme_ord_one, zero_add]
  exact hD P

lemma rrSpace_mono {D D' : ClosedPoint C →₀ ℤ} (h : D ≤ D') :
    letI := ffAlg g
    rrSpace g D ≤ rrSpace g D' := by
  rintro f (hf | hf)
  · exact Or.inl hf
  refine Or.inr fun P => ?_
  have h1 := hf P
  have h2 := h P
  omega

lemma mul_mem_rrSpace {D D' : ClosedPoint C →₀ ℤ} {u v : C.functionField}
    (hu : letI := ffAlg g; u ∈ rrSpace g D) (hv : letI := ffAlg g; v ∈ rrSpace g D') :
    letI := ffAlg g
    u * v ∈ rrSpace g (D + D') := by
  rcases hu with hu | hu
  · exact Or.inl (by rw [hu, zero_mul])
  rcases hv with hv | hv
  · exact Or.inl (by rw [hv, mul_zero])
  by_cases h0 : u = 0
  · exact Or.inl (by rw [h0, zero_mul])
  by_cases h1 : v = 0
  · exact Or.inl (by rw [h1, mul_zero])
  refine Or.inr fun P => ?_
  rw [Scheme.ord_mul h0 h1, Finsupp.add_apply]
  have := hu P
  have := hv P
  omega

/-- `Ω(f⁻¹) = Ω(f)`. -/
lemma adjoin_inv_eq {K L : Type*} [Field K] [Field L] [Algebra K L] (f : L) :
    K⟮f⁻¹⟯ = K⟮f⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K f)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K f⁻¹)))

/-- The constants lie in every local ring. -/
lemma algebraMap_mem_placeRing (P : ClosedPoint C) (c : Ω) :
    letI := ffAlg g
    algebraMap Ω C.functionField c ∈ placeRing g P :=
  ⟨_, (Stacks.BombieriStepanov.algebraMap_functionFieldAlgebra g P.1 c).symm⟩

/-- **The pole bound for the pole divisor**: `deg (f)_∞ ≤ [F : Ω(f)]`. -/
theorem deg_poleDiv_le (f : C.functionField)
    (hf : letI := ffAlg g; Transcendental Ω f)
    (hfd : letI := ffAlg g; FiniteDimensional Ω⟮f⟯ C.functionField) :
    letI := ffAlg g
    ((poleDiv g f).sum fun _ n => n) ≤ (Module.finrank Ω⟮f⟯ C.functionField : ℤ) := by
  letI := ffAlg g
  have hf0 : f ≠ 0 := hf.ne_zero
  have ht : Transcendental Ω f⁻¹ := fun h => hf (by simpa using h.inv)
  have heq : Ω⟮f⁻¹⟯ = Ω⟮f⟯ := adjoin_inv_eq f
  haveI : FiniteDimensional Ω⟮f⁻¹⟯ C.functionField := heq ▸ hfd
  have hfr : Module.finrank Ω⟮f⁻¹⟯ C.functionField = Module.finrank Ω⟮f⟯ C.functionField := by
    rw [heq]
  have hord : ∀ P : ClosedPoint C, C.ord f⁻¹ P.1 = -C.ord f P.1 := fun P => by
    have h := Scheme.ord_mul (x := P.1) hf0 (inv_ne_zero hf0)
    rw [mul_inv_cancel₀ hf0, Stacks.BombieriStepanov.scheme_ord_one] at h
    omega
  have hS : ∀ P ∈ (poleDiv g f).support, 0 < C.ord f⁻¹ P.1 := by
    intro P hP
    rw [Finsupp.mem_support_iff, poleDiv_apply g hf0] at hP
    rw [hord]
    omega
  have key := sum_ord_le_finrank g ht (algebraMap_mem_placeRing g) _ hS
  rw [hfr] at key
  refine le_trans (le_of_eq ?_) key
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  have hP' := hS P hP
  rw [hord] at hP' ⊢
  rw [poleDiv_apply g hf0]
  omega

/-- `a + b x ≠ 0` unless `a = b = 0`, for `x` transcendental. -/
lemma lin_ne_zero' {K L : Type*} [Field K] [Field L] [Algebra K L] {x : L}
    (hx : Transcendental K x) {a b : K} (hab : ¬ (a = 0 ∧ b = 0)) :
    algebraMap K L a + algebraMap K L b * x ≠ 0 := by
  intro h
  have hp : (Polynomial.C a + Polynomial.C b * Polynomial.X : K[X]) ≠ 0 := by
    intro h0
    apply hab
    have h1 := congrArg (Polynomial.coeff · 0) h0
    have h2 := congrArg (Polynomial.coeff · 1) h0
    simp at h1 h2
    exact ⟨h1, h2⟩
  apply hp
  apply transcendental_iff_injective.1 hx
  simpa [Algebra.smul_def] using h

/-- **Degree of a quadratic presentation.** If `y² + a y = b` with `a, b ∈ K(x)` and
`K(x, y) = L`, then `L` is finite of degree `≤ 2` over `K(x)`. -/
theorem finiteDimensional_and_finrank_le_two {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x y a b : L} (ha : a ∈ K⟮x⟯) (hb : b ∈ K⟮x⟯) (hrel : y ^ 2 + a * y = b)
    (htop : IntermediateField.adjoin K {x, y} = ⊤) :
    FiniteDimensional K⟮x⟯ L ∧ Module.finrank K⟮x⟯ L ≤ 2 := by
  set E := K⟮x⟯
  let p : E[X] := Polynomial.X ^ 2 + Polynomial.C ⟨a, ha⟩ * Polynomial.X - Polynomial.C ⟨b, hb⟩
  have hpm : p.Monic := by
    simp only [p]
    monicity!
  have hpdeg : p.natDegree = 2 := by
    simp only [p]
    compute_degree!
  have hpy : Polynomial.aeval y p = 0 := by
    simp only [p, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change y ^ 2 + a * y - b = 0
    rw [hrel, sub_self]
  have hint : IsIntegral E y := ⟨p, hpm, by rwa [← Polynomial.aeval_def]⟩
  have hEy : E⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective K
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top]
    exact htop
  have hfdy : FiniteDimensional E E⟮y⟯ := IntermediateField.adjoin.finiteDimensional hint
  have hfr : Module.finrank E E⟮y⟯ ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hint, ← hpdeg]
    exact Polynomial.natDegree_le_natDegree (minpoly.min E y hpm hpy)
  rw [hEy] at hfdy hfr
  have e := (IntermediateField.topEquiv (F := E) (E := L)).toLinearEquiv
  exact ⟨e.finiteDimensional, e.finrank_eq ▸ hfr⟩

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **Uniqueness of the degree-two subfield on a genus-2 curve.** -/
theorem mem_adjoin_of_finrank_le_two (hg : genus g = 2) {x x' : C.functionField}
    (hx : letI := ffAlg g; Transcendental Ω x) (hx' : letI := ffAlg g; Transcendental Ω x')
    (hfd : letI := ffAlg g; FiniteDimensional Ω⟮x⟯ C.functionField)
    (hfd' : letI := ffAlg g; FiniteDimensional Ω⟮x'⟯ C.functionField)
    (h2 : letI := ffAlg g; Module.finrank Ω⟮x⟯ C.functionField ≤ 2)
    (h2' : letI := ffAlg g; Module.finrank Ω⟮x'⟯ C.functionField ≤ 2) :
    letI := ffAlg g
    x' ∈ Ω⟮x⟯ := by
  letI := ffAlg g
  set D := poleDiv g x with hDdef
  set D' := poleDiv g x' with hD'def
  have hdD : (D.sum fun _ n => n) ≤ (Module.finrank Ω⟮x⟯ C.functionField : ℤ) :=
    deg_poleDiv_le g x hx hfd
  have hdD' : (D'.sum fun _ n => n) ≤ (Module.finrank Ω⟮x'⟯ C.functionField : ℤ) :=
    deg_poleDiv_le g x' hx' hfd'
  have hD0 : 0 ≤ D := fun P => poleDiv_nonneg g x P
  have hD0' : 0 ≤ D' := fun P => poleDiv_nonneg g x' P
  have hdeg0 : 0 ≤ (D.sum fun _ n => n) := Finsupp.sum_nonneg fun P _ => hD0 P
  have hdeg0' : 0 ≤ (D'.sum fun _ n => n) := Finsupp.sum_nonneg fun P _ => hD0' P
  -- a closed point
  obtain ⟨p₀, hp₀⟩ := (Stacks.EtaleCohomology.infinite_closedPoints_of_isCurve (f := g)).nonempty
  set P₀ : ClosedPoint C := ⟨p₀, hp₀⟩
  set m : ℤ := 4 - ((D.sum fun _ n => n) + (D'.sum fun _ n => n))
  have hm : 0 ≤ m := by
    have := hdD.trans (show ((Module.finrank Ω⟮x⟯ C.functionField : ℕ) : ℤ) ≤ 2 by exact_mod_cast h2)
    have := hdD'.trans
      (show ((Module.finrank Ω⟮x'⟯ C.functionField : ℕ) : ℤ) ≤ 2 by exact_mod_cast h2')
    omega
  set E := D + D' + Finsupp.single P₀ m
  have hE0 : D + D' ≤ E := le_add_of_nonneg_right fun P => by
    by_cases h : P = P₀
    · subst h; simpa using hm
    · simp [Finsupp.single_apply, Ne.symm h]
  have hdegE : (E.sum fun _ n => n) = 4 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl]
    omega
  -- `dim L(E) = 3`
  have hdim : Module.finrank Ω (rrSpace g E) = 3 := by
    rw [finrank_rrSpace]
    have := h0_eq_of_le g (divisorClass g E) (by rw [picardDegree_divisorClass, hdegE, hg]; norm_num)
    rw [picardDegree_divisorClass, hdegE, hg] at this
    omega
  -- the four functions
  have hmem1 : (1 : C.functionField) ∈ rrSpace g E :=
    one_mem_rrSpace g (le_trans (add_nonneg hD0 hD0') hE0)
  have hmemx : x ∈ rrSpace g E :=
    rrSpace_mono g (le_trans (le_add_of_nonneg_right hD0') hE0) (mem_rrSpace_poleDiv g x)
  have hmemx' : x' ∈ rrSpace g E :=
    rrSpace_mono g (le_trans (le_add_of_nonneg_left hD0) hE0) (mem_rrSpace_poleDiv g x')
  have hmemxx : x * x' ∈ rrSpace g E :=
    rrSpace_mono g hE0 (mul_mem_rrSpace g (mem_rrSpace_poleDiv g x) (mem_rrSpace_poleDiv g x'))
  let w : Fin 4 → C.functionField := ![1, x, x', x * x']
  have hw : ∀ i, w i ∈ rrSpace g E := fun i => by
    fin_cases i
    exacts [hmem1, hmemx, hmemx', hmemxx]
  have hfinE : FiniteDimensional Ω (rrSpace g E) :=
    FiniteDimensional.of_finrank_pos (by rw [hdim]; norm_num)
  have hnli : ¬ LinearIndependent Ω w := fun hli => by
    have h4 := finrank_span_eq_card hli
    have hle : Submodule.span Ω (Set.range w) ≤ rrSpace g E :=
      Submodule.span_le.2 (Set.range_subset_iff.2 hw)
    have := Submodule.finrank_mono hle
    rw [h4, Fintype.card_fin, hdim] at this
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hnli
  have hrel : algebraMap Ω C.functionField (c 0) + algebraMap Ω C.functionField (c 1) * x +
      x' * (algebraMap Ω C.functionField (c 2) + algebraMap Ω C.functionField (c 3) * x) = 0 := by
    have hc' : c 0 • (1 : C.functionField) + c 1 • x + c 2 • x' + c 3 • (x * x') = 0 := by
      simpa [Fin.sum_univ_four, w] using hc
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def] at hc'
    linear_combination hc'
  by_cases h23 : c 2 = 0 ∧ c 3 = 0
  · exfalso
    have h01 : c 0 = 0 ∧ c 1 = 0 := by
      by_contra h01
      apply lin_ne_zero' hx h01
      rw [h23.1, h23.2] at hrel
      simpa using hrel
    have : c i = 0 := by
      fin_cases i
      exacts [h01.1, h01.2, h23.1, h23.2]
    exact hi this
  have hden := lin_ne_zero' hx h23
  have hx'eq : x' = -(algebraMap Ω C.functionField (c 0) + algebraMap Ω C.functionField (c 1) * x) /
      (algebraMap Ω C.functionField (c 2) + algebraMap Ω C.functionField (c 3) * x) := by
    rw [eq_div_iff hden]
    linear_combination hrel
  rw [hx'eq]
  have hxm := mem_adjoin_simple_self Ω x
  have halg : ∀ a : Ω, algebraMap Ω C.functionField a ∈ Ω⟮x⟯ := fun a =>
    IntermediateField.algebraMap_mem _ a
  exact Ω⟮x⟯.div_mem (Ω⟮x⟯.neg_mem (Ω⟮x⟯.add_mem (halg _) (Ω⟮x⟯.mul_mem (halg _) hxm)))
    (Ω⟮x⟯.add_mem (halg _) (Ω⟮x⟯.mul_mem (halg _) hxm))

end RamanujanWeil.HypUnique
