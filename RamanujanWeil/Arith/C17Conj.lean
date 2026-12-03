import RamanujanWeil.Arith.C16Char
import RamanujanWeil.Arith.C1CharCount
import RamanujanWeil.Arith.C1LevelDiff

/-!
# C17 — a character twist of the level is a conjugate level

`exists_conj_descDatum`: `descDatum(L.twistChar χ) = descDatum(L.conj σ(y))` for some `y`
(`exists_conj` + `prodG_antidiag`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Descent MonoidalCategory

universe u

noncomputable section

/-- Characters of a finite group into `Fˣ` form a finite set. -/
theorem finite_addHom_units {I F : Type*} [AddCommGroup I] [Finite I] [Field F] :
    Finite (I →+ Additive Fˣ) := by
  have hmem : ∀ (f : I →+ Additive Fˣ) (x : I), Additive.toMul (f x) ∈ rootsOfUnity (Nat.card I) F :=
    fun f x => by
      rw [mem_rootsOfUnity, ← toMul_nsmul, ← map_nsmul, card_nsmul_eq_zero', map_zero, toMul_zero]
  refine Finite.of_injective
    (fun f : I →+ Additive Fˣ => fun x : I => (⟨Additive.toMul (f x), hmem f x⟩ :
      rootsOfUnity (Nat.card I) F)) ?_
  intro f g hfg
  ext x
  have := congrArg (fun φ => (φ x : Fˣ)) hfg
  simp only at this
  rw [Additive.toMul.injective this]

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil
  RamanujanWeil.Arith.Deuring.Geom.G6 RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois

open scoped Classical

attribute [local instance] constModObj

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K] {W₀ W₁ : WeierstrassCurve K} [W₀.IsElliptic]
  [W₁.IsElliptic] {S : Jac.JacSite W₀} {S₁ : Jac.JacSite W₁} {ℓ : ℕ}
  (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S₁.J (ℓ ^ (n + 1))) (n : ℕ)
  (h : DGeomGaps W₀ S ℓ) (h₁ : DGeomGaps W₁ S₁ ℓ)
  (L : CentralExt.GraphLevel ((thetaFamilyOf W₀ S h).H n) ((thetaFamilyOf W₁ S₁ h₁).H n) (v n))
  (hN : 2 ≤ ℓ ^ (n + 1)) (LD : LineWithDivisor S.J.hom (DJ W₀ S (ℓ ^ (n + 1))))
  (LD₁ : LineWithDivisor S₁.J.hom (DJ W₁ S₁ (ℓ ^ (n + 1))))
  [Finite (Γ ℓ v n)] (Q : TranslationQuotient (constJ (Γ ℓ v n)))

set_option maxHeartbeats 1600000 in
/-- **A character twist of the level is a conjugate level**, at the level of descent data. -/
theorem exists_conj_descDatum [Finite (Tor S.J (ℓ ^ (n + 1)))]
    (χ : Tor S.J (ℓ ^ (n + 1)) →+ Additive (AlgebraicClosure K)ˣ) :
    ∃ y : Tor S.J (ℓ ^ (n + 1)),
      descDatum v n h h₁ (L.twistChar χ) hN LD LD₁ Q = descDatum v n h h₁ (L.conj (L.σ y)) hN LD LD₁ Q := by
  have := finite_addHom_units (I := Tor S.J (ℓ ^ (n + 1))) (F := AlgebraicClosure K)
  obtain ⟨y, b, hb, hb'⟩ := CentralExt.GraphLevel.exists_conj ((thetaFamilyOf W₀ S h).hZ n)
    RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil.CentralExt.card_addHom_units_le L (L.twistChar χ)
  refine ⟨y, GaloisDescentData.Obj.ext rfl (heq_of_eq (funext fun g => Iso.ext ?_))⟩
  have e := prodG_antidiag v n h h₁ hN LD LD₁ (L.conj (L.σ y)) (L.twistChar χ) b
    (fun x => hb x) (fun x => hb' x) g
  change inv (prodG v n h h₁ (L.twistChar χ) hN LD LD₁ g) =
    inv (prodG v n h h₁ (L.conj (L.σ y)) hN LD LD₁ g)
  apply IsIso.inv_eq_of_hom_inv_id
  rw [e, IsIso.hom_inv_id]

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge
