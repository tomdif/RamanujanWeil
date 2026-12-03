import RamanujanWeil.Arith.DeuringG7PrincipalFin
import RamanujanWeil.Arith.C2Psi

/-!
# C2 — `PrincipalFinitenessΨ` from `ThetaJacobianModelΨ`

The proof of `principalFiniteness_of_thetaJacobianModel`, for Frobenius-stable polarizations.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory Stacks.Frobenius Stacks.PicardFunctor
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.PrincipalFin

open Stacks.Groupoids RamanujanWeil.Arith.Deuring.Geom RamanujanWeil.Arith.Deuring.Geom.G7
  RamanujanWeil.Arith.Deuring.Geom.G7.Fin RamanujanWeil.Ihara

attribute [local instance] RamanujanWeil.Ihara.fact_ringChar_prime

variable (K : Type u) [Field K] [Fintype K]

/-- **Θ + J for Frobenius-stable polarizations (named).** -/
def ThetaJacobianModelΨ : Prop :=
  ∀ (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic] (S : Jac.JacSite W)
    (S' : Jac.JacSite W'), traceOfFrob W' = traceOfFrob W →
    ¬ (ringChar K : ℤ) ∣ traceOfFrob W → traceOfFrob W ^ 2 < 4 * (Nat.card K : ℤ) →
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → IsUnit (ℓ : AlgebraicClosure K) →
      ∀ (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1)))
        (hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)) (G : ∀ n, Glue (Γ ℓ v n))
        (n : ℕ), LevelDescent.PrincipallyPolarizedTw (G n).B ((G n).πB S.π S'.π hv) →
        Nonempty (Genus2JacModel K (G n).B ((G n).πB S.π S'.π hv)) ∨
          Nonempty (ProdJacModel K (G n).B ((G n).πB S.π S'.π hv))

variable {K}

theorem principalFinitenessΨ_of_thetaJacobianModelΨ (hΘ : ThetaJacobianModelΨ K)
    (hD : Genus2FrobDescent K) : LevelDescent.PrincipalFinitenessΨ K := by
  intro W W' _ _ S S' ht hp hlt ℓ hℓ hodd hk v hv G hP
  have := finite_weierstrassCurve K
  -- the invariant of each member
  have key : ∀ n, ∃ i : Genus2.HypModel K ⊕ (WeierstrassCurve K × WeierstrassCurve K),
      Sum.elim
        (fun a => ∃ (M : Genus2JacModel K (G n).B ((G n).πB S.π S'.π hv)) (C : Genus2Curve K)
          (β : M.X ≅ fieldBaseChange (Over.mk C.t) (AlgebraicClosure K)),
          β.hom ≫ pullback.snd C.t (specAlgebraMap K (AlgebraicClosure K)) = M.s ∧
          β.hom ≫ galoisBaseChange (Over.mk C.t) (AlgebraicClosure K)
            (Jac.JacSite.frob (k := K)) = M.Ψ ≫ β.hom ∧
          letI := C.isCurve
          letI := functionFieldAlgebra K C.t
          Nonempty (C.Y.functionField ≃ₐ[K] a.FunField))
        (fun w => ∃ M : ProdJacModel K (G n).B ((G n).πB S.π S'.π hv),
          M.W₁ = w.1 ∧ M.W₂ = w.2) i := by
    intro n
    rcases hΘ W W' S S' ht hp hlt ℓ hℓ hodd hk v hv G n (hP n) with hM | hM
    · have M := Classical.choice hM
      have := M.isCurve; have := M.geomIrred; have := M.smooth; have := M.proper
      have := M.isIso_Ψ
      obtain ⟨C, β, hβ₁, hβ₂⟩ := hD M.X M.s M.genus_eq M.Ψ M.hΨ
      have := C.isCurve; have := C.smooth; have := C.proper; have := C.geomIrred
      obtain ⟨a, ha⟩ := Genus2.Pencil.genus2ModelExistence (K := K) C.Y C.t C.genus_eq
      exact ⟨Sum.inl a, M, C, β, hβ₁, hβ₂, ha⟩
    · have M := Classical.choice hM
      exact ⟨Sum.inr (M.W₁, M.W₂), M, rfl, rfl⟩
  choose inv hinv using key
  obtain ⟨n, m, hnm, heq⟩ := Finite.exists_ne_map_eq_of_infinite inv
  refine ⟨n, m, hnm, ?_⟩
  have hn := hinv n
  have hm := hinv m
  rw [heq] at hn
  rcases hi : inv m with a | w
  · rw [hi] at hn hm
    obtain ⟨M, C, β, hβ₁, hβ₂, ⟨eC⟩⟩ := hn
    obtain ⟨M', C', β', hβ₁', hβ₂', ⟨eC'⟩⟩ := hm
    have := C.isCurve; have := C.smooth; have := C.proper
    have := C'.isCurve; have := C'.smooth; have := C'.proper
    obtain ⟨φ, hφ⟩ := Genus2.exists_iso_of_hypModel C.t C'.t (Genus2.isRegular_of_smooth_field C.t)
      (Genus2.isRegular_of_smooth_field C'.t) a eC eC'
    exact exists_equivIso_of_genus2 M M' C C' β hβ₁ hβ₂ β' hβ₁' hβ₂' φ hφ
  · rw [hi] at hn hm
    obtain ⟨M, h₁, h₂⟩ := hn
    obtain ⟨M', h₁', h₂'⟩ := hm
    exact exists_equivIso_of_prod M M' (h₁.trans h₁'.symm) (h₂.trans h₂'.symm)

end RamanujanWeil.Arith.Deuring.Geom.G7.PrincipalFin

end

