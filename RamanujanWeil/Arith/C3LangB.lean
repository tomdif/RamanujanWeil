import RamanujanWeil.Arith.C3Lang
import RamanujanWeil.Arith.DeuringG7ThetaJTwist

/-!
# C3 — Lang's theorem for the Frobenius of the level quotients

`π_B² − tπ_B + q = 0` on `B_n` (`quadratic_πB`), from the relation on each Jacobian, and hence
every point of `B_n` is `π_B(y) − y` (`lang_πB`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

open RamanujanWeil.Arith.Deuring.Geom RamanujanWeil.Arith.Deuring.Geom.Jac
  RamanujanWeil.Arith.Deuring.Geom.G7 Stacks.Groupoids RamanujanWeil.Ihara

variable {K : Type u} [Field K] [Fintype K]

/-- The quadratic polynomial `X² − tX + q`. -/
abbrev quadP (t q : ℤ) : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C q

theorem quadratic_πA {W W' : WeierstrassCurve K} [W.IsElliptic] [W'.IsElliptic]
    (S : JacSite W) (S' : JacSite W') (ht : traceOfFrob W' = traceOfFrob W) :
    endPolyEval (πA S.π S'.π) (quadP (traceOfFrob W) (Nat.card K : ℤ)) = 1 := by
  have := isAbelianVariety_tensor S.J S'.J
  have h1 := PLink.comp_endPolyEval_quadratic_hom (traceOfFrob W) (Nat.card K : ℤ)
    (fst S.J S'.J) (πX := πA S.π S'.π) (πZ := S.π) (by simp [πA])
  have h2 := PLink.comp_endPolyEval_quadratic_hom (traceOfFrob W) (Nat.card K : ℤ)
    (snd S.J S'.J) (πX := πA S.π S'.π) (πZ := S'.π) (by simp [πA])
  rw [S.frob_quadratic] at h1
  rw [← ht, S'.frob_quadratic] at h2
  apply CartesianMonoidalCategory.hom_ext
  · rw [← h1]; simp [MonObj.one_comp, Hom.one_def]
  · rw [ht] at h2
    rw [← h2]; simp [MonObj.one_comp, Hom.one_def]

/-- **`π_B² − tπ_B + q = 0` on the level quotients.** -/
theorem quadratic_πB {W W' : WeierstrassCurve K} [W.IsElliptic] [W'.IsElliptic]
    (S : JacSite W) (S' : JacSite W') (ht : traceOfFrob W' = traceOfFrob W) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hk : IsUnit (ℓ : AlgebraicClosure K))
    (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1)))
    (hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)) {n : ℕ} (G : Glue (Γ ℓ v n)) :
    endPolyEval (G.πB S.π S'.π hv) (quadP (traceOfFrob W) (Nat.card K : ℤ)) = 1 := by
  have := isAbelianVariety_tensor S.J S'.J
  have := isMonHom_endPolyEval (G.πB S.π S'.π hv) (quadP (traceOfFrob W) (Nat.card K : ℤ))
  have hq := PLink.comp_endPolyEval_quadratic_hom (traceOfFrob W) (Nat.card K : ℤ) G.q
    (πX := πA S.π S'.π) (πZ := G.πB S.π S'.π hv) (G.q_πB hv)
  rw [quadratic_πA S S' ht] at hq
  obtain ⟨β, -, hβ⟩ := G.univ G.B (1 : S.J ⊗ S'.J ⟶ G.B) (fun _ _ => by simp [MonObj.comp_one])
  have e1 := hβ (endPolyEval (G.πB S.π S'.π hv) (quadP (traceOfFrob W) (Nat.card K : ℤ)))
    ⟨inferInstance, hq.trans (MonObj.one_comp _)⟩
  have e2 := hβ 1 ⟨inferInstance, MonObj.comp_one _⟩
  exact e1.trans e2.symm

/-- **Lang's theorem on `B_n`**: every point is `π_B(y) · y⁻¹`. -/
theorem lang_πB {W W' : WeierstrassCurve K} [W.IsElliptic] [W'.IsElliptic]
    (S : JacSite W) (S' : JacSite W') (ht : traceOfFrob W' = traceOfFrob W)
    (hlt : traceOfFrob W ^ 2 < 4 * (Nat.card K : ℤ)) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hk : IsUnit (ℓ : AlgebraicClosure K))
    (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1)))
    (hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)) {n : ℕ} (G : Glue (Γ ℓ v n))
    (x : Pt G.B) : ∃ y : Pt G.B, (y ≫ G.πB S.π S'.π hv) * y⁻¹ = x := by
  refine exists_lang _ (traceOfFrob W) (Nat.card K : ℤ) (quadratic_πB S S' ht hℓ hk v hv G) ?_ x
  intro h
  have : traceOfFrob W = Nat.card K + 1 := by linarith
  rw [this] at hlt
  nlinarith [sq_nonneg ((Nat.card K : ℤ) - 1)]

end RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

