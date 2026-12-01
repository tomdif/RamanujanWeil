import RamanujanWeil.Arith.C1LevelDiff

/-!
# C1 — transporting a level structure along compatible endomorphisms

`GraphLevel.map`: homomorphisms `φ, φ'` of the two extensions lying over `τ, τ'` on the kernels
(with `u τ = τ' u`) and over one `α` on the scalars carry level structures to level structures.
-/

namespace RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil

namespace CentralExt

variable {G G' K K' A : Type*} [Group G] [Group G'] [AddCommGroup K] [AddCommGroup K']
  [AddCommGroup A] {X : CentralExt G K A} {X' : CentralExt G' K' A} {u : K ≃+ K'}

/-- **Transport of a level structure.** -/
def GraphLevel.map (L : GraphLevel X X' u) (φ : G →* G) (φ' : G' →* G') (τ : K ≃+ K)
    (τ' : K' →+ K') (α : A →+ A)
    (hp : ∀ g, X.p (φ g) = Multiplicative.ofAdd (τ (Multiplicative.toAdd (X.p g))))
    (hp' : ∀ g, X'.p (φ' g) = Multiplicative.ofAdd (τ' (Multiplicative.toAdd (X'.p g))))
    (hι : ∀ a, φ (X.ι a) = X.ι (Multiplicative.ofAdd (α (Multiplicative.toAdd a))))
    (hι' : ∀ a, φ' (X'.ι a) = X'.ι (Multiplicative.ofAdd (α (Multiplicative.toAdd a))))
    (hu : ∀ x, u (τ x) = τ' (u x)) : GraphLevel X X' u where
  σ x := φ (L.σ (τ.symm x))
  σ' x := φ' (L.σ' (τ.symm x))
  hσ x := by rw [hp, L.hσ, toAdd_ofAdd, AddEquiv.apply_symm_apply]
  hσ' x := by
    rw [hp', L.hσ', toAdd_ofAdd, ← hu, AddEquiv.apply_symm_apply]
  c x y := α (L.c (τ.symm x) (τ.symm y))
  hc x y := by
    rw [← map_mul, L.hc, map_mul, hι, toAdd_ofAdd, map_add]
  hc' x y := by
    rw [← map_mul, L.hc', map_mul, hι', toAdd_ofAdd, map_add, map_neg]

/-- **Character twist** `(σ · ι(χ), σ')` of a level structure. -/
def GraphLevel.twistChar (L : GraphLevel X X' u) (χ : K →+ A) : GraphLevel X X' u where
  σ x := L.σ x * X.ι (Multiplicative.ofAdd (χ x))
  σ' := L.σ'
  hσ x := by rw [map_mul, L.hσ, p_ι, mul_one]
  hσ' := L.hσ'
  c := L.c
  hc x y := by
    have e1 : L.σ x * X.ι (Multiplicative.ofAdd (χ x)) * (L.σ y * X.ι (Multiplicative.ofAdd (χ y)))
        = L.σ x * L.σ y * (X.ι (Multiplicative.ofAdd (χ x)) * X.ι (Multiplicative.ofAdd (χ y))) := by
      rw [mul_assoc, ← mul_assoc (X.ι _) (L.σ y), X.central, mul_assoc, mul_assoc]
    rw [e1, L.hc, mul_assoc, ← map_mul X.ι, ← map_mul X.ι, mul_assoc, ← map_mul X.ι,
      map_add χ x y, ofAdd_add]
    congr 2
    exact mul_comm _ _
  hc' := L.hc'

/-- **Conjugate level structure** `(g₀ σ g₀⁻¹, σ')`. -/
def GraphLevel.conj (L : GraphLevel X X' u) (g₀ : G) : GraphLevel X X' u where
  σ x := g₀ * L.σ x * g₀⁻¹
  σ' := L.σ'
  hσ x := by rw [map_mul, map_mul, map_inv, L.hσ, mul_comm (X.p g₀), mul_assoc, mul_inv_cancel,
    mul_one]
  hσ' := L.hσ'
  c := L.c
  hc x y := by
    rw [show g₀ * L.σ x * g₀⁻¹ * (g₀ * L.σ y * g₀⁻¹) = g₀ * (L.σ x * L.σ y) * g₀⁻¹ by group,
      L.hc, mul_assoc g₀, mul_assoc (L.σ (x + y)), X.central _ g₀⁻¹]
    group
  hc' := L.hc'

end CentralExt

end RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil

