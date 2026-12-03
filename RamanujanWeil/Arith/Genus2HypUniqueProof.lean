import RamanujanWeil.Arith.Genus2HypUniqueCurve
import RamanujanWeil.Arith.Genus2HypNormalCurve
import RamanujanWeil.Arith.DeuringG7G2Rigid
import RamanujanWeil.Arith.G2FixedModelMain

/-!
# `Genus2HypUnique K`, proved

`docs/ARITH_DEURING_G7_G2RIGID.md` §4. For a smooth proper geometrically irreducible curve of
genus 2 over `k̄`, two hyperelliptic presentations `(x, y)`, `(x', y')` with
`k̄(x, y) = k̄(x', y') = k̄(X)` have `x' ∈ k̄(x)`.

Each presentation gives `[k̄(X) : k̄(x)] ≤ 2` (`HypUnique.finiteDimensional_and_finrank_le_two`), and
two functions of degree `≤ 2` on a genus-2 curve generate the same subfield
(`HypUnique.mem_adjoin_of_finrank_le_two`: pole bound + Riemann–Roch in degree 4).
-/

universe u

open AlgebraicGeometry Polynomial

namespace RamanujanWeil.Arith.Deuring.Geom.G7.Genus2Descent.Rigid

variable (K : Type u) [Field K] [Fintype K]

/-- The two `k`-algebra structures on the function field of a curve agree. -/
lemma functionFieldAlgebra_eq {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [IsCurve k s] :
    functionFieldAlgebra k s = Stacks.BombieriStepanov.functionFieldAlgebra s := rfl

/-- **`Genus2HypUnique K` holds.** -/
theorem genus2HypUnique : Genus2HypUnique K := by
  intro X s _ _ _ _ hg
  have : IsLocallyNoetherian X :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isLocallyNoetherian_of_isProper_over_field _ s
  rw [functionFieldAlgebra_eq]
  letI := Stacks.BombieriStepanov.functionFieldAlgebra s
  intro x y x' y' h f h' f' hP hE hP' hE'
  obtain ⟨hfd, h2⟩ := HypUnique.finiteDimensional_and_finrank_le_two
    (aeval_mem_E (K := K) x h) (aeval_mem_E (K := K) x f) hP.rel hE
  obtain ⟨hfd', h2'⟩ := HypUnique.finiteDimensional_and_finrank_le_two
    (aeval_mem_E (K := K) x' h') (aeval_mem_E (K := K) x' f') hP'.rel hE'
  exact HypUnique.mem_adjoin_of_finrank_le_two s hg hP.trans hP'.trans hfd hfd' h2 h2'

/-- **`Genus2HypNormal K` holds**: the hyperelliptic model is normal. -/
theorem genus2HypNormal : Genus2HypNormal K := by
  intro X s _ _ _ _ hg
  have : IsLocallyNoetherian X :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isLocallyNoetherian_of_isProper_over_field _ s
  rw [functionFieldAlgebra_eq]
  letI := Stacks.BombieriStepanov.functionFieldAlgebra s
  intro x y h f hP hE z hz
  exact HypUnique.exists_eq_of_isIntegralElem s hg hP.rel hP.deg_h hP.deg_f hP.trans hP.not_mem
    hE z hz

/-- **`Genus2FixedModel K` holds**: a genus-2 curve over `k̄` with generators satisfying a
presentation over `K` descends to `K` together with the generators. -/
theorem genus2FixedModel : Genus2FixedModel K := by
  intro X s _ _ _ _ hg
  rw [functionFieldAlgebra_eq]
  letI := Stacks.BombieriStepanov.functionFieldAlgebra s
  intro x y h₀ f₀ hP hE
  have : Finite K := inferInstance
  obtain ⟨M, t, hC, hS, hPr, hG, β, hβs, hgen, hdom, x₀, y₀, hadj, hx, hy⟩ :=
    G2FixedModel.exists_fixed_model (K := K) s x y h₀ f₀ hP.rel hP.trans hP.not_mem hE
  exact ⟨⟨M, t, hC, hS, hPr, hG, hgen.trans hg⟩, β, hβs, hdom, x₀, y₀, hadj, hx, hy⟩

/-- **`Genus2FrobDescent K` holds unconditionally.** -/
theorem genus2FrobDescent : RamanujanWeil.Arith.Deuring.Geom.G7.PrincipalFin.Genus2FrobDescent K :=
  genus2FrobDescent_of_unique_of_normal_of_model K (genus2HypUnique K) (genus2HypNormal K)
    (genus2FixedModel K)

/-- **`Genus2FrobDescent K` from `Genus2FixedModel K` alone.** -/
theorem genus2FrobDescent_of_model (hM : Genus2FixedModel K) :
    RamanujanWeil.Arith.Deuring.Geom.G7.PrincipalFin.Genus2FrobDescent K :=
  genus2FrobDescent_of_unique_of_normal_of_model K (genus2HypUnique K) (genus2HypNormal K) hM

end RamanujanWeil.Arith.Deuring.Geom.G7.Genus2Descent.Rigid

#print axioms RamanujanWeil.Arith.Deuring.Geom.G7.Genus2Descent.Rigid.genus2HypUnique
#print axioms RamanujanWeil.Arith.Deuring.Geom.G7.Genus2Descent.Rigid.genus2HypNormal
#print axioms RamanujanWeil.Arith.Deuring.Geom.G7.Genus2Descent.Rigid.genus2FrobDescent_of_model
#print axioms RamanujanWeil.Arith.Deuring.Geom.G7.Genus2Descent.Rigid.genus2FixedModel
#print axioms RamanujanWeil.Arith.Deuring.Geom.G7.Genus2Descent.Rigid.genus2FrobDescent
