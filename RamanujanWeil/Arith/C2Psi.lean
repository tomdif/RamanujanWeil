import RamanujanWeil.Arith.DeuringG7AmpleDescent
import RamanujanWeil.Arith.DeuringG7ThetaJTwist

/-!
# C2 — threading the Frobenius-compatible polarization to Deligne's bound

`PrincipalFinitenessΨ` asks for finiteness only of families polarized by Frobenius-stable
classes (`PrincipallyPolarizedΨ`). With `LevelSectionDescentΨ` this gives Deligne's bound.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open WeierstrassCurve WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.LevelDescent

open Stacks.Groupoids RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin
  RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil RamanujanWeil.Arith.Deuring.Geom.G7.DGeom
  RamanujanWeil.Ihara Stacks.EtaleCohomology Stacks.PicardFunctor
  AlgebraicGeometry.ModuliEllipticCurves.Weierstrass TensorProduct

open scoped Classical

/-- **A principal polarization moved by the twisted Frobenius only by a translation**:
`ψ^*L ≅ t_c^*L` for every twist `ψ` of `π_B`. (The twisted form is what descent delivers and
what `ThetaFrobStable` needs: with `h⁰(L) = 1` it gives `ψ⁻¹Θ = Θ − c` with no Néron–Severi
theory.) -/
def PrincipallyPolarizedTw {K : Type u} [Field K] [Fintype K]
    (B : Over (Spec (.of (AlgebraicClosure K)))) [GrpObj B] (πB : B ⟶ B) : Prop :=
  letI : B.left.Over (Spec (.of (AlgebraicClosure K))) := ⟨B.hom⟩
  ∃ (L : B.left.Modules) (_ : Stacks.Ample.IsInvertibleModule B.left L),
    Stacks.Ample.IsAmple B.left L ∧
    (letI := Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule
      (AlgebraicClosure K) B.left L
    Module.finrank (AlgebraicClosure K) Γ(L, ⊤) = 1) ∧
    ∀ ψ : B.left ≅ B.left, ThetaJ.IsTwist πB ψ →
      ∃ c : Pt B, Nonempty ((Scheme.Modules.pullback ψ.hom).obj L ≅
        (Scheme.Modules.pullback (transl c).left).obj L)

theorem principallyPolarized_of_Tw {K : Type u} [Field K] [Fintype K]
    {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B] {πB : B ⟶ B}
    (h : PrincipallyPolarizedTw B πB) : PrincipallyPolarized (AlgebraicClosure K) B := by
  obtain ⟨L, hL, hamp, hfin, -⟩ := h
  exact ⟨L, hL, hamp, hfin⟩

variable (K : Type u) [Field K] [Fintype K]

/-- **`LevelSectionDescent` with the twisted-Frobenius compatibility (named).** -/
def LevelSectionDescentTw : Prop :=
  ∀ (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic] (S : Jac.JacSite W)
    (S' : Jac.JacSite W') (ℓ : ℕ), ℓ.Prime → ℓ ≠ 2 → IsUnit (ℓ : AlgebraicClosure K) →
    ∀ (h : DGeomGaps W S ℓ) (h' : DGeomGaps W' S' ℓ)
      (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1)))
      (hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)) (n : ℕ)
      (L : CentralExt.GraphLevel ((thetaFamilyOf W S h).H n) ((thetaFamilyOf W' S' h').H n)
        (v n)) (G : Glue (Γ ℓ v n)),
      PrincipallyPolarizedTw G.B (G.πB S.π S'.π hv)

/-- **Θ + J + C for twist-stable polarizations (named).** -/
def PrincipalFinitenessΨ : Prop :=
  ∀ (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic] (S : Jac.JacSite W)
    (S' : Jac.JacSite W'), traceOfFrob W' = traceOfFrob W →
    ¬ (ringChar K : ℤ) ∣ traceOfFrob W → traceOfFrob W ^ 2 < 4 * (Nat.card K : ℤ) →
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → IsUnit (ℓ : AlgebraicClosure K) →
      ∀ (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1)))
        (hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)) (G : ∀ n, Glue (Γ ℓ v n)),
        (∀ n, PrincipallyPolarizedTw (G n).B ((G n).πB S.π S'.π hv)) →
        ∃ n m, n ≠ m ∧ ∃ e : (G n).B ≅ (G m).B,
          IsMonHom e.hom ∧ e.hom ≫ (G m).πB S.π S'.π hv = (G n).πB S.π S'.π hv ≫ e.hom

variable {K}

/-- The plain finiteness implies the Ψ one. -/
theorem principalFinitenessΨ_of (h : PrincipalFiniteness K) : PrincipalFinitenessΨ K :=
  fun W W' _ _ S S' ht hp hlt ℓ hℓ hodd hk v hv G hP =>
    h W W' S S' ht hp hlt ℓ hℓ hodd hk v hv G fun n => principallyPolarized_of_Tw (hP n)

/-- **The downstream seam from Ψ-descent and Ψ-finiteness.** -/
theorem thetaDescentFiniteness_of_splitΨΨ (hG : DGeomGapsAll K) (hD : LevelSectionDescentTw K)
    (hP : PrincipalFinitenessΨ K) : ThetaDescentFiniteness K := by
  intro W W' _ _ S S' ht hp hlt ℓ hℓ hodd hk
  refine ⟨thetaFamilyOf W S (hG W S ℓ hℓ hodd hk), thetaFamilyOf W' S' (hG W' S' ℓ hℓ hodd hk),
    ?_⟩
  intro v hv hL G
  exact hP W W' S S' ht hp hlt ℓ hℓ hodd hk v hv G fun n =>
    hD W W' S S' ℓ hℓ hodd hk _ _ v hv n (Classical.choice (hL n)) (G n)

/-- **Deligne's bound from the Ψ-split.** -/
theorem deligneBound_of_Ψ (h : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 1 ≤ n →
      letI : Fintype (GaloisField p n) := Fintype.ofFinite _
      DGeomGapsAll (GaloisField p n) ∧ LevelSectionDescentTw (GaloisField p n) ∧
        PrincipalFinitenessΨ (GaloisField p n)) :
    RamanujanTau.DeligneBound :=
  deligneBound_of_thetaDescent fun p _ n hn =>
    letI : Fintype (GaloisField p n) := Fintype.ofFinite _
    have h' := h p n hn
    thetaDescentFiniteness_of_splitΨΨ h'.1 h'.2.1 h'.2.2

end RamanujanWeil.Arith.Deuring.Geom.G7.LevelDescent

