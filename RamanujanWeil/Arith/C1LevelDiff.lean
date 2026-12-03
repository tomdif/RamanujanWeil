import RamanujanWeil.Arith.B7TwistLevel

/-!
# C1 — two level structures over the same graph differ by a character

For `GraphLevel`s `L₁ L₂` over `u`, `L₂.σ x = L₁.σ x · ι(a x)`, `L₂.σ' x = L₁.σ' x · ι(a' x)`, and
`a + a'` is additive.
-/

namespace RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil

namespace CentralExt

variable {G G' K K' A : Type*} [Group G] [Group G'] [AddCommGroup K] [AddCommGroup K']
  [AddCommGroup A] {X : CentralExt G K A} {X' : CentralExt G' K' A} {u : K ≃+ K'}

/-- Two lifts of the same class differ by a central element. -/
theorem exists_ι_of_p_eq (X : CentralExt G K A) {g h : G} (hp : X.p g = X.p h) :
    ∃ a : A, h = g * X.ι (Multiplicative.ofAdd a) := by
  obtain ⟨a, ha⟩ := (X.exact (g⁻¹ * h)).1 (by rw [map_mul, map_inv, hp, inv_mul_cancel])
  exact ⟨Multiplicative.toAdd a, by rw [ofAdd_toAdd, ha, mul_inv_cancel_left]⟩

/-- The defect identity for a re-lift: `c₁ + a x + a y = a (x+y) + c₂`. -/
theorem defect_shift {I : Type*} [AddCommGroup I] (X : CentralExt G K A) {σ₁ σ₂ : I → G}
    {c₁ c₂ : I → I → A} (a : I → A)
    (ha : ∀ x, σ₂ x = σ₁ x * X.ι (Multiplicative.ofAdd (a x)))
    (h₁ : ∀ x y, σ₁ x * σ₁ y = σ₁ (x + y) * X.ι (Multiplicative.ofAdd (c₁ x y)))
    (h₂ : ∀ x y, σ₂ x * σ₂ y = σ₂ (x + y) * X.ι (Multiplicative.ofAdd (c₂ x y))) (x y : I) :
    c₁ x y + a x + a y = a (x + y) + c₂ x y := by
  have e := h₂ x y
  rw [ha, ha, ha] at e
  have hcen := X.central
  have lhs : σ₁ x * X.ι (Multiplicative.ofAdd (a x)) * (σ₁ y * X.ι (Multiplicative.ofAdd (a y))) =
      σ₁ (x + y) * X.ι (Multiplicative.ofAdd (c₁ x y + a x + a y)) := by
    rw [mul_assoc, ← mul_assoc (X.ι _) (σ₁ y), hcen, mul_assoc, ← mul_assoc, h₁, mul_assoc,
      ← map_mul, ← map_mul, ← ofAdd_add, ← ofAdd_add, add_assoc]
  rw [lhs, mul_assoc, ← map_mul, ← ofAdd_add] at e
  have := X.inj (mul_left_cancel e)
  exact Multiplicative.ofAdd.injective this

/-- **Two level structures over the same graph differ by a character.** -/
theorem GraphLevel.exists_diff (L₁ L₂ : GraphLevel X X' u) :
    ∃ (a : K → A) (a' : K → A),
      (∀ x, L₂.σ x = L₁.σ x * X.ι (Multiplicative.ofAdd (a x))) ∧
      (∀ x, L₂.σ' x = L₁.σ' x * X'.ι (Multiplicative.ofAdd (a' x))) ∧
      ∀ x y, a (x + y) + a' (x + y) = (a x + a' x) + (a y + a' y) := by
  choose a ha using fun x => X.exists_ι_of_p_eq ((L₁.hσ x).trans (L₂.hσ x).symm)
  choose a' ha' using fun x => X'.exists_ι_of_p_eq ((L₁.hσ' x).trans (L₂.hσ' x).symm)
  refine ⟨a, a', ha, ha', fun x y => ?_⟩
  have e₁ := defect_shift X a ha L₁.hc L₂.hc x y
  have e₂ := defect_shift X' a' ha' L₁.hc' L₂.hc' x y
  calc a (x + y) + a' (x + y)
      = (a (x + y) + L₂.c x y) + (a' (x + y) + -L₂.c x y) := by abel
    _ = (L₁.c x y + a x + a y) + (-L₁.c x y + a' x + a' y) := by rw [e₁, e₂]
    _ = (a x + a' x) + (a y + a' y) := by abel

/-- **A character is a pairing**, given injectivity of `y ↦ e(y, ·)` and the counting bound
`#Hom(K, A) ≤ #K`. -/
theorem exists_pairing_eq_of_card {I : Type*} [AddCommGroup I] [Finite I] [Finite (I →+ A)]
    (e : I →+ I →+ A) (he : Function.Injective e) (hc : Nat.card (I →+ A) ≤ Nat.card I)
    (χ : I →+ A) : ∃ y, e y = χ := by
  have hbij : Function.Bijective e :=
    (Function.Injective.bijective_of_nat_card_le he hc)
  exact hbij.2 χ

/-- Conjugation by `g` multiplies `h` by `ι(commVal g h)`. -/
theorem conj_eq (X : CentralExt G K A) (g h : G) :
    g * h * g⁻¹ = X.ι (Multiplicative.ofAdd (X.commVal g h)) * h := by
  rw [X.ι_commVal]
  unfold comm
  group

/-- **Two level structures over the same graph are conjugate up to an antidiagonal shift.**
Given nondegeneracy of `X` and `#Hom(K, A) ≤ #K`, there are `y` and `b` with
`σ₂ x = σ₁(y) σ₁ x σ₁(y)⁻¹ ι(b x)` and `σ₂' x = σ₁' x ι(−b x)`. -/
theorem GraphLevel.exists_conj [Finite K] [Finite (K →+ A)]
    (hZ : ∀ g : G, (∀ h, g * h = h * g) → X.p g = 1) (hc : Nat.card (K →+ A) ≤ Nat.card K)
    (L₁ L₂ : GraphLevel X X' u) :
    ∃ (y : K) (b : K → A),
      (∀ x, L₂.σ x = L₁.σ y * L₁.σ x * (L₁.σ y)⁻¹ * X.ι (Multiplicative.ofAdd (b x))) ∧
      (∀ x, L₂.σ' x = L₁.σ' x * X'.ι (Multiplicative.ofAdd (-b x))) := by
  obtain ⟨a, a', ha, ha', hadd⟩ := L₁.exists_diff L₂
  let χ : K →+ A := AddMonoidHom.mk' (fun x => a x + a' x) hadd
  have hinj : Function.Injective X.pairing := by
    intro x x' hxx
    have := X.pairing_nondeg hZ (x - x') fun z => by
      rw [map_sub, AddMonoidHom.sub_apply, hxx, sub_self]
    exact sub_eq_zero.mp this
  obtain ⟨y, hy⟩ := exists_pairing_eq_of_card X.pairing hinj hc χ
  have hpy : ∀ x, X.commVal (L₁.σ y) (L₁.σ x) = a x + a' x := fun x => by
    rw [← X.pairing_eq, L₁.hσ, L₁.hσ, toAdd_ofAdd, toAdd_ofAdd, hy]; rfl
  refine ⟨y, fun x => -a' x, fun x => ?_, fun x => ?_⟩
  · rw [ha, conj_eq X, hpy, X.central, mul_assoc, ← map_mul, ← ofAdd_add,
      add_neg_cancel_right]
  · rw [ha', neg_neg]

end CentralExt

end RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil


