import RamanujanWeil.Arith.Genus2HypNormalCurve
import Mathlib.FieldTheory.RatFunc.Luroth
import StacksFrontier.AlgebraicGeometry.Curves.InseparableFrobeniusFactorization
import StacksFrontier.AlgebraicGeometry.Curves.InseparableFactorizationChain
import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.FunctionField

/-!
# Leaf H2: a genus-0 curve maps constantly to a curve of positive genus

Part 1 (this section): Riemann–Roch consequences on a smooth proper curve `C` over an
algebraically closed field `Ω`, with function field `F`.

* `exists_transcendental_mem`: if `dim L(D) ≥ 2`, some `t ∈ L(D)` is transcendental over `Ω`.
* `exists_adjoin_eq_top_of_genus_eq_zero`: genus `0` ⇒ `F = Ω(t)` for a transcendental `t`.
* `genus_eq_zero_of_adjoin_eq_top`: `F = Ω(s)` with `s` transcendental ⇒ genus `0`.
-/

universe u

open AlgebraicGeometry IntermediateField Stacks.Zeta RamanujanWeil.PoleBound Polynomial
open RamanujanWeil.HypUnique

namespace RamanujanWeil.H2

section Algebra

variable {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

/-- Over an algebraically closed field, an element which is not transcendental is a constant. -/
lemma mem_range_of_not_transcendental {t : F} (ht : ¬ Transcendental k t) :
    t ∈ (algebraMap k F).range := by
  have hint : IsIntegral k t := (not_not.1 ht).isIntegral
  rw [← minpoly.natDegree_eq_one_iff]
  have hd := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint)
  exact natDegree_eq_of_degree_eq_some hd

end Algebra

section Curve

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {C : Scheme.{u}} (g : C ⟶ Spec (.of Ω))
  [IsProper g] [Smooth g] [IsCurve Ω g] [IsLocallyNoetherian C]

/-- If `dim L(D) ≥ 2`, then `L(D)` contains an element transcendental over `Ω`. -/
lemma exists_transcendental_mem (D : ClosedPoint C →₀ ℤ)
    (hD : letI := ffAlg g; 2 ≤ Module.finrank Ω (rrSpace g D)) :
    letI := ffAlg g
    ∃ t ∈ rrSpace g D, Transcendental Ω t := by
  letI := ffAlg g
  by_contra hcon
  push_neg at hcon
  have hle : rrSpace g D ≤ Submodule.span Ω {(1 : C.functionField)} := by
    intro t ht
    obtain ⟨c, rfl⟩ := mem_range_of_not_transcendental (k := Ω) (hcon t ht)
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have h1 := Submodule.finrank_mono hle
  have h2 : Module.finrank Ω (Submodule.span Ω {(1 : C.functionField)}) ≤ 1 :=
    (finrank_span_singleton (one_ne_zero (α := C.functionField))).le
  omega

/-- Riemann–Roch in the nonspecial range: `dim L(E) = deg E + 1 − g` when `deg E ≥ 2g − 1`. -/
lemma finrank_rrSpace_eq_of_le (E : ClosedPoint C →₀ ℤ)
    (hE : 2 * (genus g : ℤ) - 1 ≤ (E.sum fun _ n => n)) :
    letI := ffAlg g
    (Module.finrank Ω (rrSpace g E) : ℤ) = (E.sum fun _ n => n) + 1 - genus g := by
  letI := ffAlg g
  rw [finrank_rrSpace]
  have := h0_eq_of_le g (divisorClass g E) (by rw [picardDegree_divisorClass]; exact hE)
  rw [picardDegree_divisorClass] at this
  exact this

include g in
/-- A closed point, and the degree-one divisor it defines. -/
lemma exists_closedPoint : Nonempty (ClosedPoint C) := by
  obtain ⟨p₀, hp₀⟩ := (Stacks.EtaleCohomology.infinite_closedPoints_of_isCurve (f := g)).nonempty
  exact ⟨⟨p₀, hp₀⟩⟩

lemma single_nonneg (P₀ : ClosedPoint C) {a : ℤ} (ha : 0 ≤ a) :
    0 ≤ Finsupp.single P₀ a := fun P => by
  by_cases h : P₀ = P
  · subst h; simpa using ha
  · simp [Finsupp.single_apply, h]

/-- **Genus zero ⇒ rational function field.** On a smooth proper curve of genus `0` over an
algebraically closed field there is a transcendental `t` with `Ω(t) = F`: take `t ∈ L(P₀)`
nonconstant (`dim L(P₀) = 2`); for `z ∉ Ω(t)` the map `(A, B) ↦ A(t) + B(t) z` on pairs of
polynomials of degree `≤ M` is injective into `L((z)_∞ + M P₀)`, of dimension `deg (z)_∞ + M + 1`,
which is absurd for `M > deg (z)_∞`. -/
theorem exists_adjoin_eq_top_of_genus_eq_zero (hg : genus g = 0) :
    letI := ffAlg g
    ∃ t : C.functionField, Transcendental Ω t ∧ Ω⟮t⟯ = ⊤ := by
  letI := ffAlg g
  obtain ⟨P₀⟩ := exists_closedPoint g
  set G : ClosedPoint C →₀ ℤ := Finsupp.single P₀ 1 with hGdef
  have hG0 : 0 ≤ G := single_nonneg P₀ zero_le_one
  have hdegG : (G.sum fun _ n => n) = 1 := Finsupp.sum_single_index rfl
  have hdimG : Module.finrank Ω (rrSpace g G) = 2 := by
    have := finrank_rrSpace_eq_of_le g G (by rw [hdegG, hg]; norm_num)
    rw [hdegG, hg] at this
    omega
  obtain ⟨t, htG, ht⟩ := exists_transcendental_mem g G (by rw [hdimG])
  refine ⟨t, ht, eq_top_iff.2 fun z _ => ?_⟩
  by_contra hz
  set D := poleDiv g z with hDdef
  have hD0 : 0 ≤ D := fun P => poleDiv_nonneg g z P
  set d := D.sum fun _ n => n with hddef
  have hd0 : 0 ≤ d := Finsupp.sum_nonneg fun P _ => hD0 P
  set M : ℕ := d.toNat + 1 with hMdef
  have hM : (M : ℤ) = d + 1 := by
    rw [hMdef]
    push_cast
    rw [Int.toNat_of_nonneg hd0]
  set E := D + M • G with hEdef
  have hdegE : (E.sum fun _ n => n) = d + M := by
    rw [hEdef, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), sum_nsmul_eq, hdegG]
    ring
  have hdimE : (Module.finrank Ω (rrSpace g E) : ℤ) = d + M + 1 := by
    have := finrank_rrSpace_eq_of_le g E (by rw [hdegE, hg]; push_cast; omega)
    rw [hdegE, hg] at this
    push_cast at this
    linarith
  let Ψ : (degreeLT Ω (M + 1) × degreeLT Ω (M + 1)) →ₗ[Ω] C.functionField :=
    LinearMap.coprod ((aeval t).toLinearMap ∘ₗ (degreeLT Ω (M + 1)).subtype)
      (LinearMap.mulRight Ω z ∘ₗ (aeval t).toLinearMap ∘ₗ (degreeLT Ω (M + 1)).subtype)
  have hΨ : ∀ v, Ψ v = aeval t (v.1 : Polynomial Ω) + aeval t (v.2 : Polynomial Ω) * z := fun v => rfl
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    rw [hΨ] at hv
    obtain ⟨h1, h2⟩ := add_mul_eq_zero ht hz hv
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  have hrange : LinearMap.range Ψ ≤ rrSpace g E := by
    rintro _ ⟨v, rfl⟩
    rw [hΨ]
    refine add_mem ?_ ?_
    · exact rrSpace_mono g (le_add_of_nonneg_left hD0)
        (aeval_mem_rrSpace g hG0 htG (natDegree_le_of_mem_degreeLT v.1.2))
    · rw [mul_comm]
      exact mul_mem_rrSpace g (mem_rrSpace_poleDiv g z)
        (aeval_mem_rrSpace g hG0 htG (natDegree_le_of_mem_degreeLT v.2.2))
  have hfin : FiniteDimensional Ω (rrSpace g E) :=
    FiniteDimensional.of_finrank_pos (by omega)
  have hle := Submodule.finrank_mono hrange
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, finrank_degreeLT'] at hle
  omega

/-- **A rational function field forces genus zero.** If `F = Ω(s)` with `s` transcendental,
then `deg (s)_∞ ≤ [F : Ω(s)] = 1` (pole bound); padding `(s)_∞` to a degree-one divisor `G`,
the powers `1, s, …, s^m` are independent in `L(m G)`, of dimension `m + 1 − g` for
`m = 2g`. -/
theorem genus_eq_zero_of_adjoin_eq_top {s : C.functionField}
    (hs : letI := ffAlg g; Transcendental Ω s) (htop : letI := ffAlg g; Ω⟮s⟯ = ⊤) :
    genus g = 0 := by
  letI := ffAlg g
  have key : ∀ E : IntermediateField Ω C.functionField, E = ⊤ →
      FiniteDimensional E C.functionField ∧ Module.finrank E C.functionField = 1 := by
    rintro _ rfl
    exact ⟨FiniteDimensional.of_finrank_pos (by rw [IntermediateField.finrank_top]; omega),
      IntermediateField.finrank_top⟩
  obtain ⟨hfd, h1⟩ := key _ htop
  have hdD := deg_poleDiv_le g s hs hfd
  rw [h1] at hdD
  set D := poleDiv g s with hDdef
  have hD0 : 0 ≤ D := fun P => poleDiv_nonneg g s P
  set d := D.sum fun _ n => n with hddef
  have hd0 : 0 ≤ d := Finsupp.sum_nonneg fun P _ => hD0 P
  obtain ⟨P₀⟩ := exists_closedPoint g
  set G := D + Finsupp.single P₀ (1 - d) with hGdef
  have hDG : D ≤ G := le_add_of_nonneg_right (single_nonneg P₀ (by push_cast at hdD; omega))
  have hG0 : 0 ≤ G := le_trans hD0 hDG
  have hdegG : (G.sum fun _ n => n) = 1 := by
    rw [hGdef, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl]
    ring
  set m : ℕ := 2 * genus g with hmdef
  have hdegE : ((m • G).sum fun _ n => n) = m := by
    rw [sum_nsmul_eq, hdegG, mul_one]
  have hdimE : (Module.finrank Ω (rrSpace g (m • G)) : ℤ) = m + 1 - genus g := by
    have := finrank_rrSpace_eq_of_le g (m • G) (by rw [hdegE, hmdef]; push_cast; omega)
    rw [hdegE] at this
    exact this
  let Λ : degreeLT Ω (m + 1) →ₗ[Ω] C.functionField :=
    (aeval s).toLinearMap ∘ₗ (degreeLT Ω (m + 1)).subtype
  have hinj : Function.Injective Λ := by
    intro v w hvw
    exact Subtype.ext (transcendental_iff_injective.1 hs hvw)
  have hsG : s ∈ rrSpace g G := rrSpace_mono g hDG (mem_rrSpace_poleDiv g s)
  have hrange : LinearMap.range Λ ≤ rrSpace g (m • G) := by
    rintro _ ⟨v, rfl⟩
    exact aeval_mem_rrSpace g hG0 hsG (natDegree_le_of_mem_degreeLT v.2)
  have hfin : FiniteDimensional Ω (rrSpace g (m • G)) :=
    FiniteDimensional.of_finrank_pos (by omega)
  have hle := Submodule.finrank_mono hrange
  rw [LinearMap.finrank_range_of_inj hinj, finrank_degreeLT'] at hle
  omega

end Curve

section Map

open CategoryTheory

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {X Y : Scheme.{u}}
  (sX : X ⟶ Spec (.of Ω)) (sY : Y ⟶ Spec (.of Ω))
  [IsProper sX] [Smooth sX] [IsCurve Ω sX] [IsProper sY] [Smooth sY] [IsCurve Ω sY]

/-- The map of function fields of a dominant morphism over `Ω` is `Ω`-linear for the
`ffAlg` structures. -/
lemma functionFieldMap_ffAlg (φ : X ⟶ Y) (hφ : φ ≫ sY = sX) [IsDominant φ] (c : Ω) :
    letI := ffAlg sX
    letI := ffAlg sY
    functionFieldMap φ (algebraMap Ω Y.functionField c) = algebraMap Ω X.functionField c := by
  let VX : Variety Ω := { toScheme := X, structureMap := sX }
  let VY : Variety Ω := { toScheme := Y, structureMap := sY }
  let F : Over.mk VX.structureMap ⟶ Over.mk VY.structureMap := Over.homMk φ hφ
  have : IsDominant F.left := ‹IsDominant φ›
  have h := functionFieldMap_algebraMap VX VY F c
  rw [varietyFunctionFieldAlgebra_eq_germToFunctionField VX,
    varietyFunctionFieldAlgebra_eq_germToFunctionField VY] at h
  exact h

/-- **Main lemma.** A nonconstant morphism over `Ω` from a smooth proper curve of genus `0` to a
smooth proper curve `Y` forces `genus Y = 0`. Proof: `k(X) = Ω(t)` (genus zero); the image of
`k(Y)` is a nontrivial intermediate field of `Ω(t)`, hence by Lüroth's theorem is `Ω(s)`;
so `k(Y) = Ω(s₀)` and `Y` has genus `0`. -/
theorem genus_eq_zero_of_not_constant (hX : genus sX = 0) (φ : X ⟶ Y) (hφ : φ ≫ sY = sX)
    (hnc : ¬ ∃ y : Y, ∀ x : X, φ.base x = y) : genus sY = 0 := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  -- `φ` is dominant
  obtain ⟨P⟩ := exists_closedPoint sX
  have hn : (Set.range φ).Nontrivial := by
    by_contra hcon
    apply hnc
    refine ⟨φ.base P.1, fun x => ?_⟩
    by_contra hne
    exact hcon ⟨φ.base x, ⟨x, rfl⟩, φ.base P.1, ⟨P.1, rfl⟩, hne⟩
  have : IsDominant φ := isDominant_of_nontrivial_range_of_isCurve sX sY φ hn
  letI := ffAlg sX
  letI := ffAlg sY
  let ψ : Y.functionField →ₐ[Ω] X.functionField :=
    { functionFieldMap φ with commutes' := functionFieldMap_ffAlg sX sY φ hφ }
  obtain ⟨t, ht, htop⟩ := exists_adjoin_eq_top_of_genus_eq_zero sX hX
  let e : RatFunc Ω ≃ₐ[Ω] X.functionField :=
    (RatFunc.algEquivOfTranscendental t ht).trans
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
  let θ : Y.functionField →ₐ[Ω] RatFunc Ω := e.symm.toAlgHom.comp ψ
  have hθ : Function.Injective θ := θ.toRingHom.injective
  set E' : IntermediateField Ω (RatFunc Ω) := θ.fieldRange with hE'def
  -- `E' ≠ ⊥`: `k(Y)` contains a transcendental element
  obtain ⟨Q⟩ := exists_closedPoint sY
  have hdimQ : 2 ≤ Module.finrank Ω (rrSpace sY (Finsupp.single Q (2 * (genus sY : ℤ) + 1))) := by
    have h := finrank_rrSpace_eq_of_le sY (Finsupp.single Q (2 * (genus sY : ℤ) + 1))
      (by rw [Finsupp.sum_single_index rfl]; omega)
    rw [Finsupp.sum_single_index rfl] at h
    omega
  obtain ⟨y₀, -, hy₀⟩ := exists_transcendental_mem sY _ hdimQ
  have hE' : E' ≠ ⊥ := by
    intro hbot
    have hmem : θ y₀ ∈ E' := ⟨y₀, rfl⟩
    rw [hbot, IntermediateField.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    have : y₀ = algebraMap Ω Y.functionField c := hθ (by rw [AlgHom.commutes]; exact hc.symm)
    exact hy₀ (this ▸ isAlgebraic_algebraMap c)
  -- Lüroth
  have hgen : E' = Ω⟮RatFunc.Luroth.generator E'⟯ := RatFunc.Luroth.eq_adjoin_generator
  have hgmem : RatFunc.Luroth.generator E' ∈ E' := by
    have h := IntermediateField.mem_adjoin_simple_self Ω (RatFunc.Luroth.generator E')
    rwa [← hgen] at h
  obtain ⟨s₀, hs₀⟩ := hgmem
  have hs₀t : Transcendental Ω s₀ := fun halg =>
    RatFunc.Luroth.transcendental_generator hE' (hs₀ ▸ halg.algHom θ)
  have htop' : Ω⟮s₀⟯ = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have hmem : θ y ∈ Ω⟮θ s₀⟯ := by
      rw [show θ s₀ = RatFunc.Luroth.generator E' from hs₀, ← hgen]
      exact ⟨y, rfl⟩
    rw [← Set.image_singleton, ← IntermediateField.adjoin_map,
      IntermediateField.mem_map] at hmem
    obtain ⟨w, hw, hwy⟩ := hmem
    exact (hθ hwy) ▸ hw
  exact genus_eq_zero_of_adjoin_eq_top sY hs₀t htop'

/-- **Leaf H2.** A morphism over an algebraically closed field `Ω` from a smooth proper curve of
genus `0` to a smooth proper curve of genus `1` is constant. -/
theorem const_of_genus0_genus1 (hX : genus sX = 0) (hY : genus sY = 1) (φ : X ⟶ Y)
    (hφ : φ ≫ sY = sX) : ∃ y : Y, ∀ x : X, φ.base x = y := by
  by_contra hnc
  have := genus_eq_zero_of_not_constant sX sY hX φ hφ hnc
  omega

/-- The same for any target of positive genus. -/
theorem const_of_genus_eq_zero_of_genus_ne_zero (hX : genus sX = 0) (hY : genus sY ≠ 0)
    (φ : X ⟶ Y) (hφ : φ ≫ sY = sX) : ∃ y : Y, ∀ x : X, φ.base x = y := by
  by_contra hnc
  exact hY (genus_eq_zero_of_not_constant sX sY hX φ hφ hnc)

end Map

end RamanujanWeil.H2
