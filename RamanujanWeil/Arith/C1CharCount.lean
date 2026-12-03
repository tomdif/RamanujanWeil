import Mathlib

/-!
# C1 — counting characters into a field (Dedekind–Artin)

`#Hom(I, Additive Fˣ) ≤ #I` for finite `I`, by linear independence of characters.
-/

namespace RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil.CentralExt

/-- **Dedekind–Artin counting.** -/
theorem card_addHom_units_le {I F : Type*} [AddCommGroup I] [Finite I] [Field F] :
    Nat.card (I →+ Additive Fˣ) ≤ Nat.card I := by
  classical
  have hli := linearIndependent_monoidHom (Multiplicative I) F
  let emb : (I →+ Additive Fˣ) → (Multiplicative I →* F) := fun f =>
    (Units.coeHom F).comp (AddMonoidHom.toMultiplicative f)
  have hinj : Function.Injective emb := by
    intro f g h
    ext x
    have := DFunLike.congr_fun h (Multiplicative.ofAdd x)
    exact this
  have hfin : Finite (Multiplicative I →* F) := by
    haveI : Fintype I := Fintype.ofFinite I
    exact hli.finite
  have h1 : Nat.card (I →+ Additive Fˣ) ≤ Nat.card (Multiplicative I →* F) :=
    Nat.card_le_card_of_injective emb hinj
  haveI : Fintype I := Fintype.ofFinite I
  haveI : Fintype (Multiplicative I →* F) := Fintype.ofFinite _
  have h2 : Fintype.card (Multiplicative I →* F) ≤ Module.finrank F (Multiplicative I → F) :=
    hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at h2
  rw [Nat.card_eq_fintype_card (α := Multiplicative I →* F)] at h1
  rw [Nat.card_eq_fintype_card (α := I)]
  exact h1.trans (h2.trans_eq (Fintype.card_congr Multiplicative.toAdd))

end RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil.CentralExt

