import RamanujanWeil.Arith.DeuringG7ThetaJ

/-!
# A3-ord, G7 Θ + J: `AbsFrobEpi` (the absolute Frobenius of a reduced scheme is an epimorphism)

`docs/ARITH_DEURING_G7_FROBCENTRAL.md` §1. Discharges the named Prop `G7.ThetaJ.AbsFrobEpi K`.

The absolute Frobenius `F_X` is the identity on the underlying space and `f ↦ f^p` on every ring of
sections. If `X` is reduced, `f ↦ f^p` is injective on every `Γ(X, U)`, so two morphisms
`g h : X ⟶ Y` (into an *arbitrary* scheme `Y`) with `F_X ≫ g = F_X ≫ h` agree on the underlying
maps and on all section maps (`Scheme.Hom.ext`). No separatedness of `Y` is needed.

* `pow_injective_of_isReduced`: `x ↦ x^p` is injective on a reduced ring in which `p = 0`.
* **`epi_absoluteFrobenius`**: `F_X` is an epimorphism of schemes for `X` reduced.
* `epi_absoluteFrobeniusPow`: so is every power `F_X^n`.
* **`absFrobEpi`**: `AbsFrobEpi K` (an abelian variety is integral, hence reduced).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.FrobCentral

open Stacks.Frobenius

/-- `x ↦ x^p` is injective on a reduced commutative ring in which the prime `p` vanishes. -/
theorem pow_injective_of_isReduced (R : Type*) [CommRing R] [_root_.IsReduced R] (p : ℕ)
    [hp : Fact p.Prime] (h : (p : R) = 0) {x y : R} (hxy : x ^ p = y ^ p) : x = y := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).2 h
    apply frobenius_inj R p
    simpa only [frobenius_def] using hxy

/-- Equal morphisms have the same section maps, up to the canonical identification of the
inverse images. -/
theorem app_eq_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (e : f = g) (U : Y.Opens) :
    f.app U ≫ X.presheaf.map (eqToHom (by rw [e])).op = g.app U := by
  subst e
  simp

/-- **The absolute Frobenius of a reduced scheme is an epimorphism of schemes.** -/
theorem epi_absoluteFrobenius (X : Scheme.{u}) (p : ℕ) [hp : Fact p.Prime]
    (hX : IsInCharacteristic X p) [AlgebraicGeometry.IsReduced X] :
    Epi (absoluteFrobenius X p hX) := by
  constructor
  intro Y g h hgh
  have hb : g.base = h.base := by
    have := congrArg (fun φ : X ⟶ Y => φ.base) hgh
    simpa using this
  refine Scheme.Hom.ext hb fun U => ?_
  have happ := app_eq_of_eq hgh U
  ext a
  apply pow_injective_of_isReduced Γ(X, h ⁻¹ᵁ U) p
    (cast_eq_zero_of_isInCharacteristic hX (h ⁻¹ᵁ U))
  have e1 := congrArg (fun φ => φ.hom a) happ
  rw [CommRingCat.comp_apply, ← map_pow, ← absoluteFrobenius_app_apply X p hX (g ⁻¹ᵁ U),
    ← absoluteFrobenius_app_apply X p hX (h ⁻¹ᵁ U)]
  exact e1

/-- Every power of the absolute Frobenius of a reduced scheme is an epimorphism. -/
theorem epi_absoluteFrobeniusPow (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hX : IsInCharacteristic X p) [AlgebraicGeometry.IsReduced X] (n : ℕ) :
    Epi (absoluteFrobeniusPow X p hX n) := by
  have := epi_absoluteFrobenius X p hX
  induction n with
  | zero =>
    simp only [absoluteFrobeniusPow, pow_zero]
    exact (inferInstance : Epi (𝟙 X))
  | succ n ih =>
    simp only [absoluteFrobeniusPow, pow_succ, End.mul_def] at ih ⊢
    exact epi_comp _ _

attribute [local instance] RamanujanWeil.Ihara.fact_ringChar_prime

variable (K : Type u) [Field K] [Fintype K]

/-- **`AbsFrobEpi K`**: the absolute `q`-power Frobenius of an abelian variety over `K̄` is an
epimorphism of schemes. -/
theorem absFrobEpi : ThetaJ.AbsFrobEpi K := by
  intro X _ _
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  exact epi_absoluteFrobeniusPow X.left (ringChar K) _ _

end RamanujanWeil.Arith.Deuring.Geom.G7.FrobCentral

end
