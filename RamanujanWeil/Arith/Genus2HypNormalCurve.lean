import RamanujanWeil.Arith.Genus2HypUniqueCurve

/-!
# Normality of the hyperelliptic model of a genus-2 curve

Let `C` be a smooth proper curve of genus 2 over an algebraically closed field `Ω`, `F` its
function field, and `y² + h(x) y = f(x)` a presentation (`deg h ≤ 3`, `deg f ≤ 6`, `x`
transcendental, `y ∉ Ω(x)`, `Ω(x, y) = F`). Every `z ∈ F` integral over `Ω[x]` is
`P(x) + Q(x) y` (`exists_eq_of_isIntegralElem`).

Let `D = (x)_∞`.
1. Elements integral over `Ω[x]` lie in every local ring containing `x`
   (`mem_of_isIntegralElem`), so they have poles only on `supp D`, hence lie in `L(m D)` for `m`
   large.
2. `y ∈ L(3D)`: at a pole of `x`, `w = y x⁻³` satisfies `w² + (x⁻³ h(x)) w = x⁻⁶ f(x)` with
   coefficients polynomials in `x⁻¹` (`Polynomial.reflect`), so `w` is in the local ring.
3. `Φ : (P, Q) ↦ P(x) + Q(x) y` on `Ω[X]_{≤ m} × Ω[X]_{≤ m−3}` is injective with image in `L(mD)`,
   so `2m − 1 ≤ dim L(mD)`. With `deg D ≤ 2` (pole bound) this forces `deg D = 2`, and then
   `dim L(mD) = 2m − 1` (Riemann–Roch), so `Φ` is onto `L(mD)`.
-/

universe u

open AlgebraicGeometry IntermediateField Stacks.Zeta RamanujanWeil.PoleBound Polynomial

namespace RamanujanWeil.HypUnique

section Algebra

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- An element integral over `k[x]` lies in every valuation subring containing `k` and `x`. -/
lemma mem_of_isIntegralElem (V : ValuationSubring F) (hk : ∀ c : k, algebraMap k F c ∈ V)
    {x z : F} (hxV : x ∈ V)
    (hz : (aeval x : k[X] →ₐ[k] F).toRingHom.IsIntegralElem z) : z ∈ V := by
  obtain ⟨p, hpm, hp⟩ := hz
  have hA : ∀ q : k[X], aeval x q ∈ V := fun q => by
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => by
      rw [Algebra.smul_def]
      exact V.mul_mem _ _ (hk _) (V.pow_mem hxV _)
  let φ : k[X] →+* V := (aeval x : k[X] →ₐ[k] F).toRingHom.codRestrict V.toSubring hA
  have hint : IsIntegral V z := ⟨p.map φ, hpm.map φ, by
    rw [eval₂_map]
    exact hp⟩
  obtain ⟨v, hv⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := F)).1 hint
  rw [← hv]
  exact v.2

/-- `x⁻ᴺ p(x)` is `(reflect N p)(x⁻¹)` when `deg p ≤ N`. -/
lemma aeval_reflect_inv {x : F} (hx : x ≠ 0) {N : ℕ} {p : k[X]} (hp : p.natDegree ≤ N) :
    aeval x⁻¹ (reflect N p) = aeval x p * x⁻¹ ^ N := by
  letI : Invertible x := invertibleOfNonzero hx
  have h := eval₂_reflect_mul_pow (algebraMap k F) x N p hp
  rw [invOf_eq_inv] at h
  rw [aeval_def, aeval_def, ← h, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]

/-- A polynomial in `x⁻¹` lies in a valuation subring containing `k` and `x⁻¹`. -/
lemma aeval_mem (V : ValuationSubring F) (hk : ∀ c : k, algebraMap k F c ∈ V) {u : F}
    (huV : u ∈ V) (q : k[X]) : aeval u q ∈ V := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact V.mul_mem _ _ (hk _) (V.pow_mem huV _)

/-- **The pole order of `y`.** At a valuation subring containing `x⁻¹`, `y x⁻³` is integral. -/
lemma mul_inv_pow_three_mem (V : ValuationSubring F) (hk : ∀ c : k, algebraMap k F c ∈ V)
    {x y : F} {h f : k[X]} (hx : x ≠ 0) (hxV : x⁻¹ ∈ V)
    (hrel : y ^ 2 + aeval x h * y = aeval x f) (hdh : h.natDegree ≤ 3) (hdf : f.natDegree ≤ 6) :
    y * x⁻¹ ^ 3 ∈ V := by
  set a := aeval x⁻¹ (reflect 3 h)
  set b := aeval x⁻¹ (reflect 6 f)
  have ha : a ∈ V := aeval_mem V hk hxV _
  have hb : b ∈ V := aeval_mem V hk hxV _
  have hw : (y * x⁻¹ ^ 3) ^ 2 + a * (y * x⁻¹ ^ 3) - b = 0 := by
    have ha' : a = aeval x h * x⁻¹ ^ 3 := aeval_reflect_inv hx hdh
    have hb' : b = aeval x f * x⁻¹ ^ 6 := aeval_reflect_inv hx hdf
    rw [ha', hb']
    have : x⁻¹ ^ 6 = x⁻¹ ^ 3 * x⁻¹ ^ 3 := by ring
    rw [this]
    linear_combination (x⁻¹ ^ 3 * x⁻¹ ^ 3) * hrel
  let p : V[X] := Polynomial.X ^ 2 + Polynomial.C ⟨a, ha⟩ * Polynomial.X - Polynomial.C ⟨b, hb⟩
  have hpm : p.Monic := by
    simp only [p]
    monicity!
  have hint : IsIntegral V (y * x⁻¹ ^ 3) := ⟨p, hpm, by
    simp only [p, eval₂_sub, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X]
    exact hw⟩
  obtain ⟨v, hv⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := F)).1 hint
  rw [← hv]
  exact v.2

/-- **The map `(P, Q) ↦ P(x) + Q(x) y` is injective** when `x` is transcendental and
`y ∉ k(x)`. -/
lemma add_mul_eq_zero {x y : F} (hx : Transcendental k x) (hy : y ∉ k⟮x⟯) {P Q : k[X]}
    (h : aeval x P + aeval x Q * y = 0) : P = 0 ∧ Q = 0 := by
  have hinj := transcendental_iff_injective.1 hx
  have hQ : aeval x Q = 0 := by
    by_contra hQ
    apply hy
    have : y = -aeval x P / aeval x Q := by
      rw [eq_div_iff hQ]
      linear_combination h
    rw [this]
    have hPm : aeval x P ∈ k⟮x⟯ :=
      IntermediateField.algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ x)
    have hQm : aeval x Q ∈ k⟮x⟯ :=
      IntermediateField.algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ x)
    exact k⟮x⟯.div_mem (k⟮x⟯.neg_mem hPm) hQm
  rw [hQ, zero_mul, add_zero] at h
  exact ⟨hinj (h.trans (map_zero _).symm), hinj (hQ.trans (map_zero _).symm)⟩

end Algebra

section Curve

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {C : Scheme.{u}} (g : C ⟶ Spec (.of Ω))
  [IsProper g] [Smooth g] [IsCurve Ω g] [IsLocallyNoetherian C]

/-- An element of the local ring at a closed point has nonnegative order (or is zero). -/
lemma ord_nonneg_of_mem_placeRing {P : ClosedPoint C} {z : C.functionField}
    (hz : z ∈ placeRing g P) : z = 0 ∨ 0 ≤ C.ord z P.1 := by
  haveI := dvr_closedPoint g P
  obtain ⟨a, rfl⟩ := (mem_placeRing_iff g P z).1 hz
  by_cases ha : a = 0
  · left
    rw [ha, map_zero]
  · exact Or.inr (Stacks.BombieriStepanov.ord_algebraMap_nonneg (coheight_closedPoint g P) ha)

/-- A function of nonnegative order lies in the local ring. -/
lemma mem_placeRing_of_ord_nonneg {P : ClosedPoint C} {z : C.functionField}
    (hz : 0 ≤ C.ord z P.1) : z ∈ placeRing g P := by
  haveI := dvr_closedPoint g P
  exact mem_stalkValuationSubring_of_ord_nonneg (coheight_closedPoint g P) hz

lemma pow_mem_rrSpace {D : ClosedPoint C →₀ ℤ} (hD : 0 ≤ D) {x : C.functionField}
    (hx : letI := ffAlg g; x ∈ rrSpace g D) (i : ℕ) :
    letI := ffAlg g
    x ^ i ∈ rrSpace g (i • D) := by
  letI := ffAlg g
  induction i with
  | zero =>
    rw [pow_zero, zero_smul]
    exact one_mem_rrSpace g (le_refl (0 : ClosedPoint C →₀ ℤ))
  | succ i ih =>
    rw [pow_succ, succ_nsmul]
    exact mul_mem_rrSpace g ih hx

lemma aeval_mem_rrSpace {D : ClosedPoint C →₀ ℤ} (hD : 0 ≤ D) {x : C.functionField}
    (hx : letI := ffAlg g; x ∈ rrSpace g D) {m : ℕ} {P : Polynomial Ω} (hP : P.natDegree ≤ m) :
    letI := ffAlg g
    aeval x P ∈ rrSpace g (m • D) := by
  letI := ffAlg g
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  refine sum_mem fun i hi => Submodule.smul_mem _ _ ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  exact rrSpace_mono g (nsmul_le_nsmul_left hD hi') (pow_mem_rrSpace g hD hx i)

lemma sum_nsmul_eq (D : ClosedPoint C →₀ ℤ) (m : ℕ) :
    ((m • D).sum fun _ n => n) = m * (D.sum fun _ n => n) := by
  rw [Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [nsmul_eq_mul]

/-- **Riemann–Roch on a genus-2 curve in degree `≥ 3`**: `dim L(E) = deg E − 1`. -/
lemma finrank_rrSpace_eq (hg : genus g = 2) (E : ClosedPoint C →₀ ℤ)
    (hE : 3 ≤ (E.sum fun _ n => n)) :
    letI := ffAlg g
    (Module.finrank Ω (rrSpace g E) : ℤ) = (E.sum fun _ n => n) - 1 := by
  letI := ffAlg g
  rw [finrank_rrSpace]
  have := h0_eq_of_le g (divisorClass g E) (by rw [picardDegree_divisorClass, hg]; push_cast; omega)
  rw [picardDegree_divisorClass, hg] at this
  rw [this]
  push_cast
  ring

/-- `Ω[X]_{< n}` has dimension `n`. -/
lemma finrank_degreeLT' (n : ℕ) : Module.finrank Ω (degreeLT Ω n) = n := by
  rw [(degreeLTEquiv Ω n).finrank_eq, Module.finrank_fin_fun]

lemma natDegree_le_of_mem_degreeLT {n : ℕ} {P : Polynomial Ω} (hP : P ∈ degreeLT Ω (n + 1)) :
    P.natDegree ≤ n := by
  rw [mem_degreeLT] at hP
  by_cases h0 : P = 0
  · simp [h0]
  rw [degree_eq_natDegree h0] at hP
  exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast hP)

/-- The map `Φ_m : (P, Q) ↦ P(x) + Q(x) y` on `Ω[X]_{≤ m} × Ω[X]_{≤ m − 3}`. -/
noncomputable def Φ (x y : C.functionField) (m : ℕ) :
    letI := ffAlg g
    (degreeLT Ω (m + 1) × degreeLT Ω (m - 2)) →ₗ[Ω] C.functionField :=
  letI := ffAlg g
  LinearMap.coprod ((aeval x).toLinearMap ∘ₗ (degreeLT Ω (m + 1)).subtype)
    (LinearMap.mulRight Ω y ∘ₗ (aeval x).toLinearMap ∘ₗ (degreeLT Ω (m - 2)).subtype)

lemma Φ_apply (x y : C.functionField) (m : ℕ) (v : degreeLT Ω (m + 1) × degreeLT Ω (m - 2)) :
    letI := ffAlg g
    Φ g x y m v = aeval x (v.1 : Polynomial Ω) + aeval x (v.2 : Polynomial Ω) * y := rfl

lemma Φ_injective {x y : C.functionField} (hx : letI := ffAlg g; Transcendental Ω x)
    (hy : letI := ffAlg g; y ∉ Ω⟮x⟯) (m : ℕ) :
    letI := ffAlg g
    Function.Injective (Φ g x y m) := by
  letI := ffAlg g
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  rw [Φ_apply] at hv
  obtain ⟨h1, h2⟩ := add_mul_eq_zero hx hy hv
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

lemma finrank_Φ_range {x y : C.functionField} (hx : letI := ffAlg g; Transcendental Ω x)
    (hy : letI := ffAlg g; y ∉ Ω⟮x⟯) {m : ℕ} (hm : 3 ≤ m) :
    letI := ffAlg g
    Module.finrank Ω (LinearMap.range (Φ g x y m)) = 2 * m - 1 := by
  letI := ffAlg g
  rw [LinearMap.finrank_range_of_inj (Φ_injective g hx hy m), Module.finrank_prod,
    finrank_degreeLT', finrank_degreeLT']
  omega

/-- `y ∈ L(3 (x)_∞)`. -/
lemma y_mem_rrSpace {x y : C.functionField} {h f : Polynomial Ω}
    (hrel : letI := ffAlg g; y ^ 2 + aeval x h * y = aeval x f)
    (hdh : h.natDegree ≤ 3) (hdf : f.natDegree ≤ 6) (hx0 : x ≠ 0) :
    letI := ffAlg g
    y ∈ rrSpace g (3 • poleDiv g x) := by
  letI := ffAlg g
  by_cases hy0 : y = 0
  · exact Or.inl hy0
  refine Or.inr fun P => ?_
  rw [Finsupp.smul_apply, poleDiv_apply g hx0, nsmul_eq_mul]
  by_cases hxP : 0 ≤ C.ord x P.1
  · have hint : (aeval x : Polynomial Ω →ₐ[Ω] C.functionField).toRingHom.IsIntegralElem y :=
      ⟨Polynomial.X ^ 2 + Polynomial.C h * Polynomial.X - Polynomial.C f, by monicity!, by
        simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X]
        change y ^ 2 + aeval x h * y - aeval x f = 0
        rw [hrel, sub_self]⟩
    have hyV := mem_of_isIntegralElem (placeRing g P) (algebraMap_mem_placeRing g P)
      (mem_placeRing_of_ord_nonneg g hxP) hint
    rcases ord_nonneg_of_mem_placeRing g hyV with h0 | h0
    · exact absurd h0 hy0
    · have := le_max_left 0 (-C.ord x P.1)
      omega
  · push Not at hxP
    have hinv : C.ord x⁻¹ P.1 = -C.ord x P.1 := by
      have h := Scheme.ord_mul (x := P.1) hx0 (inv_ne_zero hx0)
      rw [mul_inv_cancel₀ hx0, Stacks.BombieriStepanov.scheme_ord_one] at h
      omega
    have hxV : x⁻¹ ∈ placeRing g P := mem_placeRing_of_ord_nonneg g (by omega)
    have hw := mul_inv_pow_three_mem (placeRing g P) (algebraMap_mem_placeRing g P) hx0 hxV
      hrel hdh hdf
    rcases ord_nonneg_of_mem_placeRing g hw with h0 | h0
    · exact absurd (by simpa [hx0] using h0) hy0
    · rw [Scheme.ord_mul hy0 (pow_ne_zero _ (inv_ne_zero hx0))] at h0
      have hpow : C.ord (x⁻¹ ^ 3) P.1 = 3 * C.ord x⁻¹ P.1 := by
        have h1 := Scheme.ord_mul (x := P.1) (inv_ne_zero hx0) (inv_ne_zero hx0)
        have h2 := Scheme.ord_mul (x := P.1) (mul_ne_zero (inv_ne_zero hx0) (inv_ne_zero hx0))
          (inv_ne_zero hx0)
        rw [pow_succ, pow_two, h2, h1]
        ring
      rw [hpow, hinv] at h0
      have : max 0 (-C.ord x P.1) = -C.ord x P.1 := max_eq_right (by omega)
      rw [this]
      omega

/-- An element integral over `Ω[x]` lies in `L(m (x)_∞)` for some `m ≥ 3`. -/
lemma exists_mem_rrSpace {x z : C.functionField} (hx0 : x ≠ 0)
    (hz : letI := ffAlg g; (aeval x : Polynomial Ω →ₐ[Ω] C.functionField).toRingHom.IsIntegralElem z) :
    letI := ffAlg g
    ∃ m : ℕ, 3 ≤ m ∧ z ∈ rrSpace g (m • poleDiv g x) := by
  letI := ffAlg g
  obtain ⟨S, hS⟩ : ∃ S, S = (poleDiv g x).support := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ P ∈ S, (C.ord z P.1).natAbs := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = max 3 N := ⟨_, rfl⟩
  have hm3 : 3 ≤ m := hm ▸ le_max_left _ _
  have hmN : N ≤ m := hm ▸ le_max_right _ _
  refine ⟨m, hm3, ?_⟩
  by_cases hz0 : z = 0
  · exact Or.inl hz0
  refine Or.inr fun P => ?_
  rw [Finsupp.smul_apply, nsmul_eq_mul]
  by_cases hP : P ∈ S
  · have hDP : 1 ≤ poleDiv g x P := by
      have := Finsupp.mem_support_iff.1 (hS ▸ hP)
      have := poleDiv_nonneg g x P
      omega
    have h1 : (C.ord z P.1).natAbs ≤ m := by
      have := Finset.single_le_sum (f := fun P : ClosedPoint C => (C.ord z P.1).natAbs)
        (fun _ _ => Nat.zero_le _) hP
      omega
    have h2 : ((C.ord z P.1).natAbs : ℤ) ≤ (m : ℤ) * poleDiv g x P := by
      have : ((C.ord z P.1).natAbs : ℤ) ≤ m := by exact_mod_cast h1
      nlinarith
    have h3 : -C.ord z P.1 ≤ ((C.ord z P.1).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]
      exact neg_le_abs _
    omega
  · have hDP : poleDiv g x P = 0 := Finsupp.notMem_support_iff.1 (hS ▸ hP)
    rw [hDP, mul_zero, add_zero]
    rw [poleDiv_apply g hx0] at hDP
    have hxP : 0 ≤ C.ord x P.1 := by
      have := le_max_right 0 (-C.ord x P.1)
      omega
    have hzV := mem_of_isIntegralElem (placeRing g P) (algebraMap_mem_placeRing g P)
      (mem_placeRing_of_ord_nonneg g hxP) hz
    rcases ord_nonneg_of_mem_placeRing g hzV with h0 | h0
    · exact absurd h0 hz0
    · exact h0

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **Normality of the hyperelliptic model of a genus-2 curve.** -/
theorem exists_eq_of_isIntegralElem (hg : genus g = 2) {x y : C.functionField}
    {h f : Polynomial Ω}
    (hrel : letI := ffAlg g; y ^ 2 + aeval x h * y = aeval x f)
    (hdh : h.natDegree ≤ 3) (hdf : f.natDegree ≤ 6)
    (hx : letI := ffAlg g; Transcendental Ω x) (hy : letI := ffAlg g; y ∉ Ω⟮x⟯)
    (htop : letI := ffAlg g; IntermediateField.adjoin Ω {x, y} = ⊤) (z : C.functionField)
    (hz : letI := ffAlg g;
      (aeval x : Polynomial Ω →ₐ[Ω] C.functionField).toRingHom.IsIntegralElem z) :
    letI := ffAlg g
    ∃ P Q : Polynomial Ω, z = aeval x P + aeval x Q * y := by
  letI := ffAlg g
  have hx0 : x ≠ 0 := hx.ne_zero
  obtain ⟨D, hD⟩ : ∃ D, D = poleDiv g x := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := fun P => hD ▸ poleDiv_nonneg g x P
  have hmemE : ∀ q : Polynomial Ω, aeval x q ∈ Ω⟮x⟯ := fun q =>
    IntermediateField.algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ x)
  obtain ⟨hfd, h2⟩ := finiteDimensional_and_finrank_le_two (hmemE h) (hmemE f) hrel htop
  have hdD : (D.sum fun _ n => n) ≤ 2 := by
    have := deg_poleDiv_le g x hx hfd
    rw [← hD] at this
    have h2' : ((Module.finrank Ω⟮x⟯ C.functionField : ℕ) : ℤ) ≤ 2 := by exact_mod_cast h2
    omega
  have hdD0 : 0 ≤ (D.sum fun _ n => n) := Finsupp.sum_nonneg fun P _ => hD0 P
  have hxD : x ∈ rrSpace g D := hD ▸ mem_rrSpace_poleDiv g x
  have hyD : y ∈ rrSpace g (3 • D) := hD ▸ y_mem_rrSpace g hrel hdh hdf hx0
  -- the image of `Φ_m` lies in `L(m D)`
  have hrange : ∀ m, 3 ≤ m → LinearMap.range (Φ g x y m) ≤ rrSpace g (m • D) := by
    rintro m hm _ ⟨v, rfl⟩
    rw [Φ_apply]
    refine Submodule.add_mem _ (aeval_mem_rrSpace g hD0 hxD
      (natDegree_le_of_mem_degreeLT v.1.2)) ?_
    have hv2 : (v.2 : Polynomial Ω) ∈ degreeLT Ω ((m - 3) + 1) := by
      have : m - 2 = (m - 3) + 1 := by omega
      rw [← this]
      exact v.2.2
    have := mul_mem_rrSpace g (aeval_mem_rrSpace g hD0 hxD (natDegree_le_of_mem_degreeLT hv2)) hyD
    rwa [← add_nsmul, Nat.sub_add_cancel hm] at this
  have hfinE : ∀ m, 3 ≤ m → 1 ≤ (D.sum fun _ n => n) →
      FiniteDimensional Ω (rrSpace g (m • D)) := fun m hm h1 => by
    have := finrank_rrSpace_eq g hg (m • D) (by rw [sum_nsmul_eq]; nlinarith)
    rw [sum_nsmul_eq] at this
    exact FiniteDimensional.of_finrank_pos (by
      have : (0 : ℤ) < Module.finrank Ω (rrSpace g (m • D)) := by rw [this]; nlinarith
      exact_mod_cast this)
  -- `deg D = 2`
  have hdeg : (D.sum fun _ n => n) = 2 := by
    by_contra hne
    rcases (show (D.sum fun _ n => n) = 0 ∨ (D.sum fun _ n => n) = 1 by omega) with h0 | h1
    · -- `D = 0`: `x` has no poles
      have hDz : ∀ P, D P = 0 := by
        intro P
        by_cases hP : P ∈ D.support
        · exact (Finset.sum_eq_zero_iff_of_nonneg (fun P _ => hD0 P)).1 h0 P hP
        · exact Finsupp.notMem_support_iff.1 hP
      have hord : ∀ P : ClosedPoint C, 0 ≤ C.ord x P.1 := fun P => by
        have := hDz P
        rw [hD, poleDiv_apply g hx0] at this
        have := le_max_right 0 (-C.ord x P.1)
        omega
      obtain ⟨c, -, hc⟩ := exists_eq_algebraMap_of_ord_nonneg g hx0 hord
      exact hx (hc ▸ isAlgebraic_algebraMap c)
    · -- `deg D = 1`: `dim L(3D) = 2 < 5`
      have := finrank_rrSpace_eq g hg (3 • D) (by rw [sum_nsmul_eq, h1]; norm_num)
      rw [sum_nsmul_eq, h1] at this
      haveI := hfinE 3 le_rfl (by omega)
      have hle := Submodule.finrank_mono (hrange 3 le_rfl)
      rw [finrank_Φ_range g hx hy le_rfl] at hle
      omega
  -- `L(m D) = Φ_m(...)`
  obtain ⟨m, hm3, hzm⟩ := exists_mem_rrSpace g hx0 hz
  rw [← hD] at hzm
  haveI := hfinE m hm3 (by omega)
  have hdimm := finrank_rrSpace_eq g hg (m • D) (by rw [sum_nsmul_eq, hdeg]; omega)
  rw [sum_nsmul_eq, hdeg] at hdimm
  have heq : LinearMap.range (Φ g x y m) = rrSpace g (m • D) := by
    refine Submodule.eq_of_le_of_finrank_eq (hrange m hm3) ?_
    rw [finrank_Φ_range g hx hy hm3]
    omega
  rw [← heq] at hzm
  obtain ⟨v, hv⟩ := hzm
  exact ⟨v.1, v.2, by rw [← hv, Φ_apply]⟩

end Curve

end RamanujanWeil.HypUnique
