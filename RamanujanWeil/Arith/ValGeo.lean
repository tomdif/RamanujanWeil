import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.Local
import StacksFrontier.AlgebraicGeometry.Curves.ZetaFunction.PrincipalDivisorClass
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-!
# Values of rational functions at points, through orders (bridge B2, part 2)

On an integral locally Noetherian scheme `X`, "`f` has value `c` at `x`" is
`HasValAt x f c : f = c ∨ 1 ≤ ord_x (f − c)`, with no residue fields. At a point with a discrete
valuation ring as local ring:

* two functions with the same value differ by a function of positive order (`HasValAt.sub`);
* functions with the same value at infinitely many closed points of a curve are equal
  (`eq_of_hasValAt_infinite`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order

namespace RamanujanWeil.ValGeo

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- `f` has value `c` at `x`. -/
def HasValAt (x : X) (f c : X.functionField) : Prop := f = c ∨ 1 ≤ X.ord (f - c) x

/-- `ord(−a) = ord(a)`. -/
lemma ord_neg (x : X) (a : X.functionField) : X.ord (-a) x = X.ord a x := by
  by_cases h1 : a = 0
  · rw [h1, neg_zero]
  have hm1 : (-1 : X.functionField) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have h2 := Scheme.ord_mul (x := x) hm1 h1
  have h4 := Scheme.ord_mul (x := x) hm1 hm1
  rw [show (-1 : X.functionField) * -1 = 1 by ring, Stacks.BombieriStepanov.scheme_ord_one] at h4
  rw [show (-1 : X.functionField) * a = -a by ring] at h2
  by_cases hx : coheight x = 1
  · have h3 : X.ord (-1 : X.functionField) x = 0 := by
      have := Scheme.ord_eq_ordHom_of_coheight_eq_one hx (-1 : X.functionField)
      omega
    omega
  · simp [hx]

/-- **Same value ⇒ the difference vanishes.** -/
theorem HasValAt.sub {x : X} [IsDiscreteValuationRing (X.presheaf.stalk x)]
    {f g c : X.functionField} (hf : HasValAt x f c) (hg : HasValAt x g c) :
    f = g ∨ 1 ≤ X.ord (f - g) x := by
  by_cases h0 : f - g = 0
  · exact Or.inl (sub_eq_zero.1 h0)
  right
  rcases hf with hfc | hf
  · rcases hg with hgc | hg
    · exact absurd (by rw [hfc, hgc, sub_self]) h0
    · rw [show f - g = -(g - c) by rw [hfc]; ring, ord_neg]
      exact hg
  rcases hg with hgc | hg
  · rw [hgc]
    exact hf
  have he : f - g = (f - c) + -(g - c) := by ring
  have := Scheme.ord_add (x := x) (f := f - c) (g := -(g - c)) (by rwa [← he])
  rw [← he, ord_neg] at this
  omega

/-- **Values transport along open immersions.** -/
theorem HasValAt.pullback {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] (i : Y ⟶ X)
    [IsOpenImmersion i] [IsDominant i] {y : Y} {f c : X.functionField}
    (h : HasValAt (i.base y) f c) :
    HasValAt y (dominantFunctionFieldMap i f) (dominantFunctionFieldMap i c) := by
  rcases h with h | h
  · exact Or.inl (by rw [h])
  · right
    rw [← map_sub, Stacks.Chow.ord_dominantFunctionFieldMap_of_isOpenImmersion]
    exact h

/-- **Functions with the same values at infinitely many points are equal**, given finiteness of
the zero set of a nonzero function. -/
theorem eq_of_hasValAt_infinite {S : Set X} (hS : S.Infinite)
    (hdvr : ∀ x ∈ S, IsDiscreteValuationRing (X.presheaf.stalk x))
    (hfin : ∀ h : X.functionField, h ≠ 0 → {x ∈ S | X.ord h x ≠ 0}.Finite)
    {f g : X.functionField} (c : X → X.functionField)
    (hf : ∀ x ∈ S, HasValAt x f (c x)) (hg : ∀ x ∈ S, HasValAt x g (c x)) : f = g := by
  by_contra hne
  have h0 : f - g ≠ 0 := sub_ne_zero.2 hne
  apply hS
  refine (hfin _ h0).subset fun x hx => ⟨hx, ?_⟩
  have := hdvr x hx
  rcases (hf x hx).sub (hg x hx) with h | h
  · exact absurd h hne
  · omega

/-- Strict ultrametric: if `ord b > ord a` then `ord (a + b) = ord a`. -/
lemma ord_add_eq_of_lt {x : X} [IsDiscreteValuationRing (X.presheaf.stalk x)]
    {a b : X.functionField} (ha : a ≠ 0) (hab : a + b ≠ 0)
    (h : b = 0 ∨ X.ord a x < X.ord b x) : X.ord (a + b) x = X.ord a x := by
  rcases h with rfl | h
  · rw [add_zero]
  have h1 := Scheme.ord_add (x := x) hab
  have h2 : a = (a + b) + -b := by ring
  have h3 := Scheme.ord_add (x := x) (f := a + b) (g := -b) (by rwa [← h2])
  rw [← h2, ord_neg] at h3
  omega

/-- A function with a value of order `0` has order `0`. -/
lemma ord_eq_zero_of_hasValAt {x : X} [IsDiscreteValuationRing (X.presheaf.stalk x)]
    {b β : X.functionField} (hβ : β ≠ 0) (hβ0 : X.ord β x = 0) (hb : HasValAt x b β) :
    X.ord b x = 0 := by
  rcases hb with rfl | hb
  · exact hβ0
  have : b = β + (b - β) := by ring
  by_cases hb0 : b = 0
  · exfalso
    rw [hb0, zero_sub, ord_neg] at hb
    omega
  rw [this, ord_add_eq_of_lt hβ (by rwa [← this]) (by
    by_cases h : b - β = 0
    · exact Or.inl h
    · exact Or.inr (by omega)), hβ0]

/-- **Values multiply** (for functions and values of nonnegative order). -/
theorem HasValAt.mul {x : X} [IsDiscreteValuationRing (X.presheaf.stalk x)]
    {a b α β : X.functionField} (ha : HasValAt x a α) (hb : HasValAt x b β)
    (hα : α = 0 ∨ 0 ≤ X.ord α x) (hβ : β = 0 ∨ 0 ≤ X.ord β x) :
    HasValAt x (a * b) (α * β) := by
  by_cases h0 : a * b - α * β = 0
  · exact Or.inl (sub_eq_zero.1 h0)
  right
  have he : a * b - α * β = a * (b - β) + β * (a - α) := by ring
  -- `ord a ≥ 0`
  have hao : a = 0 ∨ 0 ≤ X.ord a x := by
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    right
    rcases ha with rfl | ha
    · rcases hα with rfl | hα
      · exact absurd rfl ha0
      · exact hα
    have : a = α + (a - α) := by ring
    rcases hα with rfl | hα
    · rw [zero_add] at this
      rw [this]
      have : a - 0 = a := sub_zero a
      omega
    have := Scheme.ord_add (x := x) (f := α) (g := a - α) (by rwa [← this])
    rw [← (show a = α + (a - α) by ring)] at this
    omega
  have t1 : a * (b - β) = 0 ∨ 1 ≤ X.ord (a * (b - β)) x := by
    rcases hao with h | h
    · exact Or.inl (by rw [h, zero_mul])
    rcases hb with hb | hb
    · exact Or.inl (by rw [hb, sub_self, mul_zero])
    by_cases ha0 : a = 0
    · exact Or.inl (by rw [ha0, zero_mul])
    by_cases hd : b - β = 0
    · exact Or.inl (by rw [hd, mul_zero])
    exact Or.inr (by rw [Scheme.ord_mul ha0 hd]; omega)
  have t2 : β * (a - α) = 0 ∨ 1 ≤ X.ord (β * (a - α)) x := by
    rcases hβ with h | h
    · exact Or.inl (by rw [h, zero_mul])
    rcases ha with ha | ha
    · exact Or.inl (by rw [ha, sub_self, mul_zero])
    by_cases hβ0 : β = 0
    · exact Or.inl (by rw [hβ0, zero_mul])
    by_cases hd : a - α = 0
    · exact Or.inl (by rw [hd, mul_zero])
    exact Or.inr (by rw [Scheme.ord_mul hβ0 hd]; omega)
  rw [he]
  rw [he] at h0
  rcases t1 with t1 | t1
  · rw [t1, zero_add] at h0 ⊢
    rcases t2 with t2 | t2
    · exact absurd t2 h0
    · exact t2
  rcases t2 with t2 | t2
  · rw [t2, add_zero]
    exact t1
  have := Scheme.ord_add (x := x) h0
  omega

/-- **Values invert** (for a value of order `0`). -/
theorem HasValAt.inv {x : X} [IsDiscreteValuationRing (X.presheaf.stalk x)]
    {b β : X.functionField} (hb : HasValAt x b β) (hβ : β ≠ 0) (hβ0 : X.ord β x = 0) :
    HasValAt x b⁻¹ β⁻¹ := by
  have hbo := ord_eq_zero_of_hasValAt hβ hβ0 hb
  have hb0 : b ≠ 0 := by
    rintro rfl
    rcases hb with h | h
    · exact hβ h.symm
    · rw [zero_sub, ord_neg] at h
      omega
  rcases hb with rfl | hb
  · exact Or.inl rfl
  by_cases h0 : b⁻¹ - β⁻¹ = 0
  · exact Or.inl (sub_eq_zero.1 h0)
  right
  have he : b⁻¹ - β⁻¹ = (β - b) * (b⁻¹ * β⁻¹) := by field_simp
  have hd : β - b ≠ 0 := by
    intro h
    apply h0
    rw [he, h, zero_mul]
  have hbinv : X.ord b⁻¹ x = 0 := by
    have := Scheme.ord_mul (x := x) hb0 (inv_ne_zero hb0)
    rw [mul_inv_cancel₀ hb0, Stacks.BombieriStepanov.scheme_ord_one] at this
    omega
  have hβinv : X.ord β⁻¹ x = 0 := by
    have := Scheme.ord_mul (x := x) hβ (inv_ne_zero hβ)
    rw [mul_inv_cancel₀ hβ, Stacks.BombieriStepanov.scheme_ord_one] at this
    omega
  rw [he, Scheme.ord_mul hd (mul_ne_zero (inv_ne_zero hb0) (inv_ne_zero hβ)),
    Scheme.ord_mul (inv_ne_zero hb0) (inv_ne_zero hβ), hbinv, hβinv,
    show β - b = -(b - β) by ring, ord_neg]
  omega

end RamanujanWeil.ValGeo
