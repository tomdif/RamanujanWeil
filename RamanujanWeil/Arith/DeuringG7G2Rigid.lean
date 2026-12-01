import RamanujanWeil.Arith.DeuringG7G2Desc2Canon
import RamanujanWeil.Arith.DeuringG7G2RigidAlg
import RamanujanWeil.Arith.DeuringG7G2RigidFrob

/-!
# A3-ord, G7 C-descent: `Genus2PresRigid` and `Genus2FixedDescent` from smaller named Props

`docs/ARITH_DEURING_G7_G2RIGID.md`. Targets: `Genus2PresRigid K`
(`Arith/DeuringG7G2Desc2Canon.lean`) and `Genus2FixedDescent K`
(`Arith/DeuringG7Genus2Descent.lean`), hence `Genus2FrobDescent K`.

Named Props (all Frobenius-free):

* **`Genus2HypUnique K`** (uniqueness of the `g¹₂`): for two presentations `(x, y)`, `(x', y')`
  of `k̄(X)`, `x' ∈ k̄(x)`.
* **`Genus2HypNormal K`** (normality of the hyperelliptic model): for every presentation
  `(x, y)` of `k̄(X)`, every element integral over `k̄[x]` lies in `k̄[x] ⊕ k̄[x] y`.
* **`Genus2FixedModel K`** (`DeuringG7G2RigidFrob`): descent of the curve with its generators
  over `K`, matching `x, y`.

Proved:

* **`genus2PresRigid_of_unique_of_normal`**: `Genus2HypUnique K → Genus2HypNormal K →
  Genus2PresRigid K` (`rigid_of_normal`, applying `Genus2HypNormal` also to the inverted
  presentation `(x⁻¹, y x⁻³)`, and `Genus2HypUnique` in both directions).
* **`genus2FrobDescent_of_unique_of_normal_of_model`**: the three Props give
  `Genus2FrobDescent K` (with `genus2FixedDescent_of_model` and
  `genus2FrobDescent_of_presRigid_of_fixed`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Stacks.Frobenius

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.Genus2Descent.Rigid

open RamanujanWeil.Arith.Deuring.Geom RamanujanWeil.Arith.Deuring.Geom.G7
  RamanujanWeil.Arith.Deuring.Geom.G7.PrincipalFin RamanujanWeil.Ihara
  RamanujanWeil.Arith.Deuring.Geom.G7.Genus2Descent
  RamanujanWeil.Arith.Deuring.Geom.G7.Genus2Descent.Desc2

attribute [local instance] RamanujanWeil.Ihara.fact_ringChar_prime

set_option linter.unusedSectionVars false

variable (K : Type u) [Field K] [Fintype K]

/-- **Uniqueness of the `g¹₂` (named).** For two hyperelliptic presentations `(x, y)`,
`(x', y')` of the function field of a genus-2 curve over `k̄`, `x' ∈ k̄(x)`.

Mathematically: `x'` defines `φ' : X → ℙ¹` of degree `[k̄(X) : k̄(x')] = 2` (Tag 0BXZ, 0CCR),
so `L' = φ'^* 𝒪(1)` has degree 2 and `h⁰(L') ≥ 2`; Riemann–Roch and Serre duality give
`h⁰(ω ⊗ L'⁻¹) ≥ 1` in degree 0, so `L' ≅ ω`. The same holds for `x`, so `x` and `x'` are ratios
of two bases of `H⁰(ω)`, and `x'` is a Möbius function of `x`. -/
def Genus2HypUnique : Prop :=
  ∀ (X : Scheme.{u}) (s : X ⟶ Spec (.of (AlgebraicClosure K)))
    [IsCurve (AlgebraicClosure K) s] [GeometricallyIrreducible s] [Smooth s] [IsProper s],
    genus s = 2 →
      letI := functionFieldAlgebra (AlgebraicClosure K) s
      ∀ (x y x' y' : X.functionField) (h f h' f' : (AlgebraicClosure K)[X]),
        Pres x y h f → E₂ K x y = ⊤ → Pres x' y' h' f' → E₂ K x' y' = ⊤ → x' ∈ E K x

/-- **Normality of the hyperelliptic model (named).** For every hyperelliptic presentation
`(x, y)` of the function field of a genus-2 curve over `k̄`, the integral closure of `k̄[x]` is
`k̄[x] ⊕ k̄[x] y`.

Mathematically: the integral closure of `k̄[x]` is `𝒪(φ⁻¹ 𝔸¹)` for `φ = x : X → ℙ¹`, and
`k̄[x, y] ⊆ 𝒪(φ⁻¹ 𝔸¹)` has finite colength `δ`; the model `y² + h y = f` with `deg h ≤ 3`,
`deg f ≤ 6` has arithmetic genus 2 (weighted projective model of type `(1, 3, 1)`), so
`2 = g(X) = 2 − δ`, i.e. `δ = 0`. -/
def Genus2HypNormal : Prop :=
  ∀ (X : Scheme.{u}) (s : X ⟶ Spec (.of (AlgebraicClosure K)))
    [IsCurve (AlgebraicClosure K) s] [GeometricallyIrreducible s] [Smooth s] [IsProper s],
    genus s = 2 →
      letI := functionFieldAlgebra (AlgebraicClosure K) s
      ∀ (x y : X.functionField) (h f : (AlgebraicClosure K)[X]),
        Pres x y h f → E₂ K x y = ⊤ → IsNormalPres K x y

/-- **Rigidity of the hyperelliptic model from uniqueness of the `g¹₂` and normality.** -/
theorem genus2PresRigid_of_unique_of_normal (hU : Genus2HypUnique K) (hN : Genus2HypNormal K) :
    Genus2PresRigid K := by
  intro X s _ _ _ _ hg
  letI := functionFieldAlgebra (AlgebraicClosure K) s
  intro x y x' y' h f h' f' hP hE hP' hE'
  obtain ⟨hPi, hEi⟩ := pres_inv_zero hP
  exact rigid_of_normal hP hP' (hN X s hg x y h f hP hE)
    (hN X s hg _ _ _ _ hPi (hEi.trans hE))
    (hU X s hg x y x' y' h f h' f' hP hE hP' hE') (hU X s hg x' y' x y h' f' h f hP' hE' hP hE)

/-- **`Genus2FrobDescent` from the three Frobenius-free named Props.** -/
theorem genus2FrobDescent_of_unique_of_normal_of_model (hU : Genus2HypUnique K)
    (hN : Genus2HypNormal K) (hM : Genus2FixedModel K) : Genus2FrobDescent K :=
  Desc2.genus2FrobDescent_of_presRigid_of_fixed K (genus2PresRigid_of_unique_of_normal K hU hN)
    (genus2FixedDescent_of_model hM)

end RamanujanWeil.Arith.Deuring.Geom.G7.Genus2Descent.Rigid
