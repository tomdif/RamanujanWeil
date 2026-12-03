import RamanujanWeil.Arith.DeuringG7DAlg

/-!
# B7 — twisting a level structure by a character

For a homomorphism `χ : K →+ A`, `σ x ↦ σ x · ι(χ x)` (on the first factor) is again a level
structure over the same graph with the same defect: `ι` is central and `χ` is additive.
-/

namespace RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil

namespace CentralExt

variable {G G' K K' A : Type*} [Group G] [Group G'] [AddCommGroup K] [AddCommGroup K']
  [AddCommGroup A] {X : CentralExt G K A} {X' : CentralExt G' K' A} {u : K ≃+ K'}

/-- **The twist of a level structure by a character.** -/
def GraphLevel.twist (L : GraphLevel X X' u) (χ : K →+ A) : GraphLevel X X' u where
  σ x := L.σ x * X.ι (Multiplicative.ofAdd (χ x))
  σ' := L.σ'
  hσ x := by rw [map_mul, L.hσ, p_ι, mul_one]
  hσ' := L.hσ'
  c := L.c
  hc x y := by
    have hcen := X.central
    calc L.σ x * X.ι (Multiplicative.ofAdd (χ x)) * (L.σ y * X.ι (Multiplicative.ofAdd (χ y)))
        = L.σ x * L.σ y * (X.ι (Multiplicative.ofAdd (χ x)) * X.ι (Multiplicative.ofAdd (χ y))) := by
          rw [mul_assoc, ← mul_assoc (X.ι _) (L.σ y), hcen]
          simp only [mul_assoc]
      _ = L.σ (x + y) * X.ι (Multiplicative.ofAdd (L.c x y)) *
            X.ι (Multiplicative.ofAdd (χ (x + y))) := by
          rw [L.hc, ← map_mul, ← ofAdd_add, ← map_add]
      _ = L.σ (x + y) * X.ι (Multiplicative.ofAdd (χ (x + y))) *
            X.ι (Multiplicative.ofAdd (L.c x y)) := by
          rw [mul_assoc, hcen, ← mul_assoc]
  hc' := L.hc'

end CentralExt

end RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil

