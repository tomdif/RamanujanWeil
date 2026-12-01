import StacksFrontier.AlgebraicGeometry.RegularSectionSequence.Basic

/-!
# C3 — the zero scheme is invariant under module isomorphisms and unit scalars
-/

universe u

open AlgebraicGeometry CategoryTheory Opposite

namespace RamanujanWeil.C3

open Stacks.RegularSectionSequence

/-- The generating set of the zero ideal on `U` only shrinks along a module map. -/
lemma gens_subset {X : Scheme.{u}} {M M' : X.Modules} (f : M ⟶ M') (t : Γ(M, ⊤))
    (U : X.affineOpens) :
    {a : Γ(X, U.1) | ∃ φ : Γ(M', U.1) →ₗ[Γ(X, U.1)] Γ(X, U.1),
      a = φ (M'.presheaf.map (homOfLE le_top).op (Scheme.Modules.Hom.app f ⊤ t))} ⊆
    {a : Γ(X, U.1) | ∃ φ : Γ(M, U.1) →ₗ[Γ(X, U.1)] Γ(X, U.1),
      a = φ (M.presheaf.map (homOfLE le_top).op t)} := by
  rintro a ⟨φ, rfl⟩
  let fU : Γ(M, U.1) →ₗ[Γ(X, U.1)] Γ(M', U.1) :=
    { toFun := (Scheme.Modules.Hom.app f U.1).hom
      map_add' := map_add _
      map_smul' := fun r x => Scheme.Modules.Hom.app_smul f r x }
  refine ⟨φ ∘ₗ fU, ?_⟩
  simp only [LinearMap.coe_comp, Function.comp_apply]
  congr 1
  have := congrArg (fun g => g.hom t)
    (f.mapPresheaf.naturality (homOfLE (le_top : U.1 ≤ ⊤)).op)
  exact this.symm

/-- **The zero scheme is invariant under a module isomorphism.** -/
theorem zeroScheme_iso {X : Scheme.{u}} {M M' : X.Modules} (e : M ≅ M') (t : Γ(M, ⊤)) :
    zeroScheme X M' (Scheme.Modules.Hom.app e.hom ⊤ t) = zeroScheme X M t := by
  unfold zeroScheme
  congr 1
  funext U
  apply le_antisymm
  · exact Ideal.span_mono (gens_subset e.hom t U)
  · have ht : Scheme.Modules.Hom.app e.inv ⊤ (Scheme.Modules.Hom.app e.hom ⊤ t) = t := by
      change Scheme.Modules.Hom.app (e.hom ≫ e.inv) ⊤ t = t
      rw [e.hom_inv_id]; rfl
    have := gens_subset e.inv (Scheme.Modules.Hom.app e.hom ⊤ t) U
    rw [ht] at this
    exact Ideal.span_mono this

lemma gens_smul_subset {X : Scheme.{u}} {M : X.Modules} (r : Γ(X, ⊤)) (t : Γ(M, ⊤))
    (U : X.affineOpens) :
    {a : Γ(X, U.1) | ∃ φ : Γ(M, U.1) →ₗ[Γ(X, U.1)] Γ(X, U.1),
      a = φ (M.presheaf.map (homOfLE le_top).op (r • t))} ⊆
    {a : Γ(X, U.1) | ∃ φ : Γ(M, U.1) →ₗ[Γ(X, U.1)] Γ(X, U.1),
      a = φ (M.presheaf.map (homOfLE le_top).op t)} := by
  rintro a ⟨φ, rfl⟩
  refine ⟨X.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op r • φ, ?_⟩
  rw [LinearMap.smul_apply, ← map_smul, ← Scheme.Modules.map_smul]

/-- **The zero scheme is invariant under a unit scalar.** -/
theorem zeroScheme_smul {X : Scheme.{u}} {M : X.Modules} (r : Γ(X, ⊤)ˣ) (t : Γ(M, ⊤)) :
    zeroScheme X M ((r : Γ(X, ⊤)) • t) = zeroScheme X M t := by
  unfold zeroScheme
  congr 1
  funext U
  apply le_antisymm
  · exact Ideal.span_mono (gens_smul_subset _ t U)
  · have := gens_smul_subset (M := M) ((r⁻¹ : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) ((r : Γ(X, ⊤)) • t) U
    rw [smul_smul, Units.inv_mul, one_smul] at this
    exact Ideal.span_mono this

end RamanujanWeil.C3

