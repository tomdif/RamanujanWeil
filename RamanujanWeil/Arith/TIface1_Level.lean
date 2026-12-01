import RamanujanWeil.Arith.C19Final

/-!
# TIface1 — the level polarization of a level quotient (interface R0)

`LevelPolarization S S' v hv n G` records everything `C19Final.levelSectionDescentTw_proved`
constructs on `G.B` for the level quotient `q : J × J' → G.B = (J × J')/Γ_n`, instead of
forgetting it:

* an invertible ample `L` with `h⁰(L) = 1` (a principal polarization);
* the twist property `ψ^*L ≅ t_c^*L` for every twisted Frobenius `ψ` of `π_B`;
* line bundles `LD = 𝒪(N·O)` on `J` and `LD' = 𝒪(N·O')` on `J'` (`N = ℓⁿ⁺¹`), given with a
  section of divisor `N·O`;
* an isomorphism `q^*L ≅ LD ⊠ LD'`.

`LevelSectionDescentLvl K` is the statement that every level quotient carries one.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.LevelIface

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil
  RamanujanWeil.Arith.Deuring.Geom.G6 RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois
  RamanujanWeil.Arith.Deuring.Geom.G7.LevelDescent RamanujanWeil.Arith.Deuring.Geom.G7.DGeom
  RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge Stacks.Descent

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K]

/-- `L` is ample on `B` (over `k̄`). -/
def AmpleOver (B : Over (Spec (.of (AlgebraicClosure K)))) (L : B.left.Modules)
    (hL : Stacks.Ample.IsInvertibleModule B.left L) : Prop :=
  haveI := hL
  letI : B.left.Over (Spec (.of (AlgebraicClosure K))) := ⟨B.hom⟩
  Stacks.Ample.IsAmple B.left L

/-- `h⁰(B, L) = 1` (over `k̄`). -/
def H0One (B : Over (Spec (.of (AlgebraicClosure K)))) (L : B.left.Modules) : Prop :=
  letI := Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule
    (AlgebraicClosure K) B.left L
  Module.finrank (AlgebraicClosure K) Γ(L, ⊤) = 1

/-- **The level polarization of a level quotient.** -/
structure LevelPolarization {W W' : WeierstrassCurve K} [W.IsElliptic] [W'.IsElliptic]
    (S : Jac.JacSite W) (S' : Jac.JacSite W') {ℓ : ℕ}
    (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1)))
    (hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)) (n : ℕ) (G : Glue (Γ ℓ v n)) where
  /-- The polarization. -/
  L : G.B.left.Modules
  inv : Stacks.Ample.IsInvertibleModule G.B.left L
  amp : AmpleOver G.B L inv
  h0 : H0One G.B L
  tw : ∀ ψ : G.B.left ≅ G.B.left, ThetaJ.IsTwist (G.πB S.π S'.π hv) ψ →
    ∃ c : Pt G.B, Nonempty ((Scheme.Modules.pullback ψ.hom).obj L ≅
      (Scheme.Modules.pullback (transl c).left).obj L)
  /-- `𝒪(N·O)` on `J`. -/
  LD : LineWithDivisor S.J.hom (DJ W S (ℓ ^ (n + 1)))
  /-- `𝒪(N·O')` on `J'`. -/
  LD' : LineWithDivisor S'.J.hom (DJ W' S' (ℓ ^ (n + 1)))
  /-- `q^*L ≅ 𝒪(N·O) ⊠ 𝒪(N·O')`. -/
  pullIso : (Scheme.Modules.pullback G.q.left).obj L ≅
    externalTensorProduct S.J.hom S'.J.hom LD.L LD'.L

/-- A level polarization is a twist-stable principal polarization. -/
theorem LevelPolarization.toTw {W W' : WeierstrassCurve K} [W.IsElliptic] [W'.IsElliptic]
    {S : Jac.JacSite W} {S' : Jac.JacSite W'} {ℓ : ℕ}
    {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))}
    {hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)} {n : ℕ} {G : Glue (Γ ℓ v n)}
    (P : LevelPolarization S S' v hv n G) : PrincipallyPolarizedTw G.B (G.πB S.π S'.π hv) :=
  ⟨P.L, P.inv, P.amp, P.h0, P.tw⟩

variable (K)

/-- **`LevelSectionDescent`, keeping the level data (named).** Same binders as
`LevelSectionDescentTw`; the conclusion is a `LevelPolarization`. -/
def LevelSectionDescentLvl : Prop :=
  ∀ (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic] (S : Jac.JacSite W)
    (S' : Jac.JacSite W') (ℓ : ℕ), ℓ.Prime → ℓ ≠ 2 → IsUnit (ℓ : AlgebraicClosure K) →
    ∀ (h : DGeomGaps W S ℓ) (h' : DGeomGaps W' S' ℓ)
      (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1)))
      (hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)) (n : ℕ)
      (_ : CentralExt.GraphLevel ((thetaFamilyOf W S h).H n) ((thetaFamilyOf W' S' h').H n)
        (v n)) (G : Glue (Γ ℓ v n)),
      Nonempty (LevelPolarization S S' v hv n G)

variable {K}

theorem levelSectionDescentTw_of_lvl (h : LevelSectionDescentLvl K) : LevelSectionDescentTw K :=
  fun W W' _ _ S S' ℓ hℓ hodd hk h₁ h₂ v hv n L G =>
    (Classical.choice (h W W' S S' ℓ hℓ hodd hk h₁ h₂ v hv n L G)).toTw

end RamanujanWeil.Arith.Deuring.Geom.G7.LevelIface
