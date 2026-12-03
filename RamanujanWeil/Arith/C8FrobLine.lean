import RamanujanWeil.Arith.B8JTheta
import RamanujanWeil.Arith.DeuringG7ThetaJTwist

/-!
# C8 — the twisted Frobenius fixes `𝒪(N·O)` on `J`

A scheme automorphism `ψ` of `J` fixing the origin preserves the divisor `N·O`
(`pullDiv_DJ_of_fix`), hence `ψ^*𝒪(N·O) ≅ 𝒪(N·O)` (`exists_iso_twist_LD`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 Stacks.Zeta

open scoped Classical

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]
  (S : Jac.JacSite W₀)

/-- The origin of `J`, as a point of the underlying space. -/
abbrev pt0 : (𝟙_ (Over (Spec (.of (AlgebraicClosure K))))).left :=
  (show Spec (.of (AlgebraicClosure K)) from IsLocalRing.closedPoint (AlgebraicClosure K))

abbrev eJ : S.J.left := (η[S.J]).left.base (pt0 (K := K))

lemma inv_base_base {X Y : Scheme.{u}} (j : X ⟶ Y) [IsIso j] (y : X) :
    (inv j).base (j.base y) = y := by
  rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]; rfl

theorem ιJ_eJ : (ιJ W₀ S).base (eJ W₀ S) = (Jac.zeroPt W₀).base (pt0 (K := K)) := by
  have h := congrArg CommaMorphism.left S.zeroO_comp_aj
  simp only [Over.comp_left, S.zeroO_left] at h
  have hl : (inv S.aj).left = inv S.aj.left := by
    rw [← cancel_epi S.aj.left, ← Over.comp_left, IsIso.hom_inv_id, IsIso.hom_inv_id]; rfl
  change (inv S.aj).left.base ((η[S.J]).left.base (pt0 (K := K))) = _
  rw [hl]
  have e := congrArg (fun φ : (𝟙_ (Over (Spec (.of (AlgebraicClosure K))))).left ⟶ S.J.left =>
    φ.base (pt0 (K := K))) h
  refine (congrArg (inv S.aj.left).base e.symm).trans ?_
  change (inv S.aj.left).base (S.aj.left.base ((Jac.zeroPt W₀).base (pt0 (K := K)))) = _
  rw [inv_base_base]

theorem ιJ_eq_iff (y : S.J.left) :
    (ιJ W₀ S).base y = (Jac.zeroPt W₀).base (pt0 (K := K)) ↔ y = eJ W₀ S := by
  constructor
  · intro hy
    rw [← ιJ_eJ] at hy
    have := congrArg (inv (ιJ W₀ S)).base hy
    rwa [inv_base_base, inv_base_base] at this
  · rintro rfl; exact ιJ_eJ W₀ S

/-- **An automorphism fixing the origin preserves `N·O`.** -/
theorem pullDiv_DJ_of_fix (ψ : S.J.left ⟶ S.J.left) [IsIso ψ]
    (hψ : ψ.base (eJ W₀ S) = eJ W₀ S) (N : ℕ) :
    pullDiv ψ (DJ W₀ S N) = DJ W₀ S N := by
  ext x
  rw [pullDiv_apply, DJ, pullDiv₂_apply, pullDiv₂_apply, DO, Finsupp.single_apply,
    Finsupp.single_apply]
  congr 1
  apply propext
  have hx : ∀ y : ClosedPoint S.J.left, (Opt W₀ = ptEquiv₂ (ιJ W₀ S) y) ↔ y.1 = eJ W₀ S := by
    intro y
    rw [eq_comm, Subtype.ext_iff]
    exact ιJ_eq_iff W₀ S y.1
  rw [hx, hx]
  change ψ.base x.1 = eJ W₀ S ↔ x.1 = eJ W₀ S
  constructor
  · intro h
    have := congrArg (inv ψ).base h
    rw [← hψ, inv_base_base, inv_base_base] at this
    exact this
  · rintro h; rw [h, hψ]

/-- A twist fixes the origin of `J`. -/
theorem twist_fix_eJ (ψ : S.J.left ≅ S.J.left)
    (hone : η[S.J].left ≫ ψ.hom = RamanujanWeil.Arith.Deuring.Descent.Fq K ≫ η[S.J].left) :
    ψ.hom.base (eJ W₀ S) = eJ W₀ S := by
  have e := congrArg (fun φ : (𝟙_ (Over (Spec (.of (AlgebraicClosure K))))).left ⟶ S.J.left =>
    φ.base (pt0 (K := K))) hone
  refine e.trans ?_
  change (η[S.J]).left.base ((RamanujanWeil.Arith.Deuring.Descent.Fq K).base (pt0 (K := K))) = _
  congr 1
  exact Subsingleton.elim (α := PrimeSpectrum (AlgebraicClosure K)) _ _

/-- **`ψ^*𝒪(N·O) ≅ 𝒪(N·O)`** for an automorphism `ψ` of `J` fixing the origin. -/
theorem exists_iso_LD_of_fix (ψ : S.J.left ⟶ S.J.left) [IsIso ψ]
    (hψ : ψ.base (eJ W₀ S) = eJ W₀ S) {N : ℕ} (LD : LineWithDivisor S.J.hom (DJ W₀ S N)) :
    Nonempty (LD.L.restrict ψ ≅ LD.L) := by
  have hdiv : pullDiv ψ (DJ W₀ S N) = DJ W₀ S N + divOf S.J.hom (one_ne_zero (α := S.J.left.functionField)) := by
    have h0 : divOf S.J.hom (one_ne_zero (α := S.J.left.functionField)) = 0 := by
      ext x
      rw [divOf_apply, Finsupp.coe_zero, Pi.zero_apply]
      simp
    rw [h0, add_zero]
    exact pullDiv_DJ_of_fix W₀ S ψ hψ N
  obtain ⟨Φ, -, -⟩ := exists_thetaIso S.J.hom ψ LD one_ne_zero hdiv
  exact ⟨Φ⟩

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

