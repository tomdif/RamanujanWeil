import RamanujanWeil.Arith.C9Transport
import RamanujanWeil.Arith.C7InvEnd

/-!
# C9 — two descent data on an invertible module differ by scalars

On a scheme over `k` with `Γ(𝒪) = k`, if `D'` and `D` are Galois descent data on the same
invertible module, then `φ'_σ = c(σ) • φ_σ` for scalars `c(σ) ∈ k` (`exists_scalar_ratio`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Descent

universe v u

noncomputable section

namespace RamanujanWeil.C9

variable {G : Type v} [Group G] {X Y : Scheme.{u}} (f : X ⟶ Y) (a : Gᵐᵒᵖ →* Aut (Over.mk f))
  (k : Type u) [Field k] (π : X ⟶ Spec (.of k))
  [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop)]

/-- **Two data on an invertible module differ by scalars.** -/
theorem exists_scalar_ratio (D : GaloisDescentData G f a)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 D.module]
    (φ' : ∀ σ : G, D.module ≅ (Scheme.Modules.pullback (GaloisDescentData.twist G f a σ)).obj
      D.module) (σ : G) :
    letI := modulesLinearOverField k π
    ∃ c : k, (φ' σ).hom = c • (D.φ σ).hom := by
  letI := modulesLinearOverField k π
  obtain ⟨c, hc⟩ := RamanujanWeil.C7.exists_eq_smul_id_of_isInvertible k π D.module
    ((φ' σ).hom ≫ (D.φ σ).inv)
  refine ⟨c, ?_⟩
  have : (φ' σ).hom = ((φ' σ).hom ≫ (D.φ σ).inv) ≫ (D.φ σ).hom := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [this, hc, Linear.smul_comp, Category.id_comp]

omit [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop)] in
/-- Scalars are detected on an isomorphism of a nonzero module. -/
theorem smul_iso_cancel {P Q : X.Modules} (e : P ≅ Q) (hP : 𝟙 P ≠ 0) (c d : k)
    (h : letI := modulesLinearOverField k π; c • e.hom = d • e.hom) : c = d := by
  letI := modulesLinearOverField k π
  have h1 : c • 𝟙 P = d • 𝟙 P := by
    have := congrArg (· ≫ e.inv) h
    simpa only [Linear.smul_comp, Iso.hom_inv_id] using this
  by_contra hne
  apply hP
  have h2 : (c - d) • 𝟙 P = 0 := by rw [sub_smul, h1, sub_self]
  exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)

/-- **The scalar ratio of two descent data is a character.** -/
theorem scalar_ratio_mul (D : GaloisDescentData G f a) (hP : 𝟙 D.module ≠ 0)
    (φ' : ∀ σ : G, D.module ≅ (Scheme.Modules.pullback (GaloisDescentData.twist G f a σ)).obj
      D.module)
    (hcoc : ∀ σ τ, φ' (σ * τ) = φ' σ ≪≫
      (Scheme.Modules.pullback (GaloisDescentData.twist G f a σ)).mapIso (φ' τ) ≪≫
        (GaloisDescentData.pullbackMulIso G f a σ τ).app D.module)
    (hlin : ∀ σ (c : k) {M N : X.Modules} (g : M ⟶ N),
      letI := modulesLinearOverField k π
      (Scheme.Modules.pullback (GaloisDescentData.twist G f a σ)).map (c • g) =
        c • (Scheme.Modules.pullback (GaloisDescentData.twist G f a σ)).map g)
    (c : G → k) (hc : ∀ σ, letI := modulesLinearOverField k π; (φ' σ).hom = c σ • (D.φ σ).hom)
    (σ τ : G) : c (σ * τ) = c σ * c τ := by
  letI := modulesLinearOverField k π
  apply smul_iso_cancel k π (D.φ (σ * τ)) hP
  rw [← hc, hcoc σ τ, D.cocycle σ τ]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, hc, hlin, Linear.smul_comp,
    Linear.comp_smul, smul_smul, mul_comm (c σ)]

end RamanujanWeil.C9

