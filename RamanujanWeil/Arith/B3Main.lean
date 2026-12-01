import RamanujanWeil.Arith.B3Poles
import StacksFrontier.AlgebraicGeometry.Curves.ZetaFunction.LinearSystem
import StacksFrontier.AlgebraicGeometry.Curves.ZetaFunction.PointDivisorClass
import RamanujanWeil.Arith.DeuringG7LevelDescentRep

/-!
# Bridge B3: `Ψ(L_alg(N·O)) = L(N·O)` on `E_W`

The algebraic Riemann–Roch space `rrSpace W N = span{xⁱ, xʲy : 2i ≤ N, 2j + 3 ≤ N}` of `k̄(W)`
is carried by `Ψ : k̄(W) ≃ₐ k̄(E_W)` onto the Riemann–Roch space `L(N·O)` of the curve `E_W`
(`map_rrSpace_eq`): the inclusion from the pole orders at `O` and regularity on the chart, and
equality since both have dimension `N` (Riemann–Roch in genus one).
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WeierstrassCurve
  WeierstrassCurve.Affine Polynomial Order

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open RamanujanWeil.Ihara RamanujanWeil.ChartBaseChange RamanujanWeil.ChartPoints
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.ValGeo
open RamanujanWeil.ChartOrder Stacks.Zeta
open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]

local notation "k̄" => AlgebraicClosure K

/-- The divisor `N·O`. -/
def DO (N : ℕ) : ClosedPoint (Jac.Ew W₀) →₀ ℤ := Finsupp.single (Opt W₀) (N : ℤ)

theorem genus_gw : genus (Jac.gw W₀) = 1 := genus_projOf_baseChange W₀ (AlgebraicClosure K)

/-- **`dim L(N·O) = N`** for `N ≥ 1`. -/
theorem finrank_rrSpace_DO {N : ℕ} (hN : 1 ≤ N) :
    letI := ffAlg (Jac.gw W₀)
    Module.finrank k̄ (Stacks.Zeta.rrSpace (Jac.gw W₀) (DO W₀ N)) = N := by
  letI := ffAlg (Jac.gw W₀)
  rw [Stacks.Zeta.finrank_rrSpace]
  have hdeg : Stacks.Picard.picardDegree (Jac.gw W₀) (topologicalKrullDim_le_one (Jac.gw W₀))
      (divisorClass (Jac.gw W₀) (DO W₀ N)) = N := by
    rw [picardDegree_divisorClass, DO, Finsupp.sum_single_index rfl]
  have h := h0_eq_of_le (Jac.gw W₀) (divisorClass (Jac.gw W₀) (DO W₀ N))
    (by rw [hdeg, genus_gw]; push_cast; omega)
  rw [hdeg, genus_gw] at h
  push_cast at h
  omega

lemma ord_pow' {x : Jac.Ew W₀} {a : (Jac.Ew W₀).functionField} (ha : a ≠ 0) (n : ℕ) :
    (Jac.Ew W₀).ord (a ^ n) x = n * (Jac.Ew W₀).ord a x := by
  induction n with
  | zero => simp [Stacks.BombieriStepanov.scheme_ord_one]
  | succ n ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

/-- A monomial `xⁱ yᵉ` in the coordinate ring. -/
lemma Ψ_monomial_mem (i e : ℕ) (he : e ≤ 1) {N : ℕ} (hN : 2 * i + 3 * e ≤ N) :
    letI := ffAlg (Jac.gw W₀)
    Ψ W₀ (genX (Wbar W₀) ^ i * genY (Wbar W₀) ^ e) ∈
      Stacks.Zeta.rrSpace (Jac.gw W₀) (DO W₀ N) := by
  letI := ffAlg (Jac.gw W₀)
  set f := Ψ W₀ (genX (Wbar W₀) ^ i * genY (Wbar W₀) ^ e)
  have hx0 : Ψ W₀ (genX (Wbar W₀)) ≠ 0 := (map_ne_zero_iff _ (Ψ W₀).injective).2
    (fun h => transcendental_genX (Wbar W₀) (h ▸ isAlgebraic_zero))
  have hy0 : Ψ W₀ (genY (Wbar W₀)) ≠ 0 := (map_ne_zero_iff _ (Ψ W₀).injective).2
    (fun h => transcendental_genY (Wbar W₀) (h ▸ isAlgebraic_zero))
  have hf : f = Ψ W₀ (genX (Wbar W₀)) ^ i * Ψ W₀ (genY (Wbar W₀)) ^ e := by
    simp [f, map_mul, map_pow]
  have hf0 : f ≠ 0 := by rw [hf]; exact mul_ne_zero (pow_ne_zero _ hx0) (pow_ne_zero _ hy0)
  refine Or.inr fun P => ?_
  have hD : 0 ≤ DO W₀ N P := by
    unfold DO
    rw [Finsupp.single_apply]
    split_ifs <;> omega
  by_cases hP : P.1 ∈ Set.range (jC W₀).base
  · obtain ⟨y, hy⟩ := hP
    have hy0 : y.asIdeal ≠ ⊥ := ne_bot_of_closed W₀ (by rw [hy]; exact P.2)
    have hreg := ord_Ψ_nonneg W₀ (xR (Wbar W₀) ^ i * yR (Wbar W₀) ^ e) y hy0
    rw [map_mul, map_pow, map_pow] at hreg
    change 0 ≤ (Jac.Ew W₀).ord f _ at hreg
    rw [hy] at hreg
    omega
  · have hPO : P = Opt W₀ := Subtype.ext (eq_zero_of_not_mem_range W₀ P.1 hP)
    subst hPO
    have hDO : DO W₀ N (Opt W₀) = N := by simp [DO]
    rw [hDO, hf, Scheme.ord_mul (pow_ne_zero _ hx0) (pow_ne_zero _ hy0)]
    have hxp := ord_pow' W₀ (x := (Opt W₀).1) hx0 i
    have hyp := ord_pow' W₀ (x := (Opt W₀).1) hy0 e
    rw [hxp, hyp]
    have h1 := ord_O_genX W₀
    have h2 := ord_O_genY W₀
    have : (i : ℤ) * (Jac.Ew W₀).ord (Ψ W₀ (genX (Wbar W₀))) (Opt W₀).1 ≥ (i : ℤ) * -2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have : (e : ℤ) * (Jac.Ew W₀).ord (Ψ W₀ (genY (Wbar W₀))) (Opt W₀).1 ≥ (e : ℤ) * -3 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    omega

/-- **Bridge B3**: `Ψ` carries the algebraic `L(N·O)` onto the Riemann–Roch space of `E_W`. -/
theorem map_rrSpace_eq {N : ℕ} (hN : 1 ≤ N) :
    letI := ffAlg (Jac.gw W₀)
    (DGeom.rrSpace (Wbar W₀) N).map (ΨA W₀).toLinearMap =
      Stacks.Zeta.rrSpace (Jac.gw W₀) (DO W₀ N) := by
  letI := ffAlg (Jac.gw W₀)
  have hle : (DGeom.rrSpace (Wbar W₀) N).map (ΨA W₀).toLinearMap ≤
      Stacks.Zeta.rrSpace (Jac.gw W₀) (DO W₀ N) := by
    rw [Submodule.map_le_iff_le_comap, DGeom.rrSpace, Submodule.span_le]
    rintro f (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · have := Ψ_monomial_mem W₀ i 0 (by norm_num) (N := N) (by simpa using hi)
      rw [pow_zero, mul_one] at this
      exact this
    · have := Ψ_monomial_mem W₀ j 1 le_rfl (N := N) (by simpa using hj)
      rw [pow_one] at this
      exact this
  have : FiniteDimensional k̄ (Stacks.Zeta.rrSpace (Jac.gw W₀) (DO W₀ N)) :=
    Module.finite_of_finrank_pos (by rw [finrank_rrSpace_DO W₀ hN]; omega)
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [finrank_rrSpace_DO W₀ hN, LinearEquiv.finrank_map_eq (ΨA W₀).toLinearEquiv,
    LevelDescent.finrank_rrSpace (W := Wbar W₀) hN]

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

#print axioms RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge.map_rrSpace_eq
