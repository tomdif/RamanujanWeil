import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# C7 — `Γ(X, 𝒪) = k` for an integral universally closed scheme over `k = k̄`
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace RamanujanWeil.C7

/-- **`k → Γ(X, 𝒪_X)` is an isomorphism** for `X` integral and universally closed over an
algebraically closed field `k`. -/
theorem isIso_ΓSpecIso_inv_appTop (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X] [UniversallyClosed f] :
    IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) := by
  let F := (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop
  have hF : F.hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed f
  letI := (isField_of_universallyClosed k f).toField
  letI : Algebra k Γ(X, ⊤) := F.hom.toAlgebra
  have : Algebra.IsIntegral k Γ(X, ⊤) := ⟨fun x => hF x⟩
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := Γ(X, ⊤))
  exact (ConcreteCategory.isIso_iff_bijective F).2 hb

end RamanujanWeil.C7

