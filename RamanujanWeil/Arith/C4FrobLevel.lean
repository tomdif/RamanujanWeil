import RamanujanWeil.Arith.C4FrobTheta
import RamanujanWeil.Arith.C4FrobAJ
import RamanujanWeil.Arith.C1LevelMap

/-!
# C4 — the Frobenius-transported level structure

On `W̄ = W⁄K̄`, the coordinate Frobenius `σ_q` gives `frobTheta`; over the torsion it is
`torAct π` (`thetaFamily_p_frobTheta`), so a level structure `L` transports to `L^F`.
-/

open CategoryTheory AlgebraicGeometry WeierstrassCurve WeierstrassCurve.Affine RamanujanWeil.C4
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

open RamanujanWeil.Ihara RamanujanWeil.Arith.Deuring.Descent RamanujanWeil.Arith.Deuring.Geom
  RamanujanWeil.Arith.Deuring.Geom.Coord Stacks.Groupoids RamanujanWeil.Arith.Deuring.Geom.G7

open scoped Classical

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]

/-- `W̄` is fixed by `σ_q`. -/
theorem wbar_map_σq : WeierstrassCurve.map (Wbar W₀) ((σq K : AlgebraicClosure K ≃+* _) :
    AlgebraicClosure K →+* AlgebraicClosure K) = Wbar W₀ := by
  change WeierstrassCurve.map (WeierstrassCurve.map W₀ (algebraMap K (AlgebraicClosure K))) _ = _
  refine (WeierstrassCurve.map_map W₀ _ _).trans ?_
  congr 1
  ext a
  exact (frobAlg K).commutes a

/-- `σPt` for `σ_q` is Mathlib's `Point.map` along `frobAlg`. -/
theorem σPt_σq (P : ((Wbar W₀)⁄(AlgebraicClosure K)).Point) :
    σPt (Wbar W₀) (σq K) (wbar_map_σq W₀) P =
      WeierstrassCurve.Affine.Point.map (W' := W₀) (frobAlg K).toAlgHom P := by
  rcases P with _ | ⟨x, y, h⟩
  · have h0 : (Point.zero : ((Wbar W₀)⁄(AlgebraicClosure K)).Point) = 0 := rfl
    rw [h0, map_zero]; rfl
  · unfold σPt
    rw [AddMonoidHom.comp_apply, ptMap_some, castPt_some]
    rfl

variable (S : Jac.JacSite W₀) {ℓ : ℕ} (h : DGeomGaps W₀ S ℓ)

/-- The Abel–Jacobi identification of the gaps. -/
abbrev eAJ := h.aj.choose

theorem eAJ_σ (P : ((Wbar W₀)⁄(AlgebraicClosure K)).Point) :
    eAJ W₀ S h (σPt (Wbar W₀) (σq K) (wbar_map_σq W₀) P) =
      Additive.ofMul (Additive.toMul (eAJ W₀ S h P) ≫ S.π) := by
  rw [σPt_σq]
  exact aj_frob W₀ S _ h.aj.choose_spec P

/-- **The theta-family projection intertwines `frobTheta` with `torAct π`.** -/
theorem thetaFamily_p_frobTheta (n : ℕ)
    (g : thetaGroup (Wbar W₀) (rrSpace (Wbar W₀) (ℓ ^ (n + 1)))) :
    ((thetaFamilyOf W₀ S h).H n).p
        (frobTheta (Wbar W₀) (σq K) (wbar_map_σq W₀) (ℓ ^ (n + 1)) g) =
      Multiplicative.ofAdd (torAct S.π _ (Multiplicative.toAdd (((thetaFamilyOf W₀ S h).H n).p g))) := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  change eAJ W₀ S h (σPt (Wbar W₀) (σq K) (wbar_map_σq W₀) (g : Amb (Wbar W₀)).right.toAdd) =
    Additive.ofMul (Additive.toMul (eAJ W₀ S h (g : Amb (Wbar W₀)).right.toAdd) ≫ S.π)
  exact eAJ_σ W₀ S h _

include h in
theorem torAct_val (N : ℕ) (x : Tor S.J N) :
    ((torAct S.π N x : Tor S.J N) : Additive (Pt S.J)) =
      eAJ W₀ S h (σPt (Wbar W₀) (σq K) (wbar_map_σq W₀)
        ((eAJ W₀ S h).symm (x : Additive (Pt S.J)))) := by
  rw [eAJ_σ, AddEquiv.apply_symm_apply]
  rfl

include h in
theorem torAct_bijective (N : ℕ) : Function.Bijective (torAct S.π N) := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · have h1 : eAJ W₀ S h (σPt (Wbar W₀) (σq K) (wbar_map_σq W₀)
          ((eAJ W₀ S h).symm (x : Additive (Pt S.J)))) =
        eAJ W₀ S h (σPt (Wbar W₀) (σq K) (wbar_map_σq W₀)
          ((eAJ W₀ S h).symm (y : Additive (Pt S.J)))) := by
      rw [← torAct_val, ← torAct_val, hxy]
    have h2 := (eAJ W₀ S h).injective h1
    rw [σPt_σq, σPt_σq] at h2
    have h3 := Point.map_injective (W' := W₀) (frobAlg K).toAlgHom h2
    exact Subtype.ext ((eAJ W₀ S h).symm.injective h3)
  · set P := (eAJ W₀ S h).symm (y : Additive (Pt S.J))
    set Q : ((Wbar W₀)⁄(AlgebraicClosure K)).Point :=
      Point.map (W' := W₀) (frobAlg K).symm.toAlgHom P
    have hσQ : σPt (Wbar W₀) (σq K) (wbar_map_σq W₀) Q = P := by
      rw [σPt_σq]
      refine (Point.map_map (W' := W₀) (frobAlg K).symm.toAlgHom (frobAlg K).toAlgHom P).trans ?_
      have : (frobAlg K).toAlgHom.comp (frobAlg K).symm.toAlgHom = AlgHom.id _ _ := by
        ext a; simp
      rw [this]
      rcases P with _ | _ <;> rfl
    have hQ : eAJ W₀ S h Q ∈ Tor S.J N := by
      have hy := y.2
      change (N : ℤ) • (y : Additive (Pt S.J)) = 0 at hy
      change (N : ℤ) • eAJ W₀ S h Q = 0
      rw [← map_zsmul]
      have hP : (N : ℤ) • P = 0 := by
        rw [← map_zsmul, hy, map_zero]
      have : (N : ℤ) • Q = 0 :=
        ((map_zsmul (Point.map (W' := W₀) (frobAlg K).symm.toAlgHom) (N : ℤ) P).symm.trans
          (congrArg (Point.map (W' := W₀) (frobAlg K).symm.toAlgHom) hP)).trans (map_zero _)
      rw [this, map_zero]
    refine ⟨⟨eAJ W₀ S h Q, hQ⟩, Subtype.ext ?_⟩
    rw [torAct_val]
    change eAJ W₀ S h (σPt (Wbar W₀) (σq K) (wbar_map_σq W₀) ((eAJ W₀ S h).symm (eAJ W₀ S h Q))) = _
    rw [AddEquiv.symm_apply_apply, hσQ, AddEquiv.apply_symm_apply]

/-- `torAct π` as an additive equivalence of `J[N]`. -/
def torFrob (N : ℕ) : Tor S.J N ≃+ Tor S.J N :=
  AddEquiv.ofBijective (torAct S.π N) (torAct_bijective W₀ S h N)

/-- The Frobenius of the scalars `Additive K̄^×`. -/
abbrev ασ : Additive (AlgebraicClosure K)ˣ →+ Additive (AlgebraicClosure K)ˣ :=
  (Units.map ((σq K : AlgebraicClosure K ≃+* _) : AlgebraicClosure K →+* _).toMonoidHom).toAdditive

theorem thetaFamily_ι_frobTheta (n : ℕ) (a : Multiplicative (Additive (AlgebraicClosure K)ˣ)) :
    frobTheta (Wbar W₀) (σq K) (wbar_map_σq W₀) (ℓ ^ (n + 1)) (((thetaFamilyOf W₀ S h).H n).ι a) =
      ((thetaFamilyOf W₀ S h).H n).ι (Multiplicative.ofAdd (ασ (Multiplicative.toAdd a))) :=
  frobTheta_scalar (Wbar W₀) (σq K) (wbar_map_σq W₀) _ _

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

open RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil RamanujanWeil.Arith.Deuring.Geom.Jac
  RamanujanWeil.Ihara RamanujanWeil.Arith.Deuring.Descent RamanujanWeil.Arith.Deuring.Geom
  RamanujanWeil.Arith.Deuring.Geom.Coord Stacks.Groupoids RamanujanWeil.Arith.Deuring.Geom.G7

open scoped Classical

variable {K : Type u} [Field K] [Fintype K] {W W' : WeierstrassCurve K} [W.IsElliptic]
  [W'.IsElliptic] {S : JacSite W} {S' : JacSite W'} {ℓ : ℕ}

/-- **The Frobenius-transported level structure** `L^F`. -/
def levelFrob (h : DGeomGaps W S ℓ) (h' : DGeomGaps W' S' ℓ)
    (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1)))
    (hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)) (n : ℕ)
    (L : CentralExt.GraphLevel ((thetaFamilyOf W S h).H n) ((thetaFamilyOf W' S' h').H n) (v n)) :
    CentralExt.GraphLevel ((thetaFamilyOf W S h).H n) ((thetaFamilyOf W' S' h').H n) (v n) :=
  L.map (frobTheta (Wbar W) (σq K) (wbar_map_σq W) (ℓ ^ (n + 1)))
    (frobTheta (Wbar W') (σq K) (wbar_map_σq W') (ℓ ^ (n + 1)))
    (torFrob W S h _) (torAct S'.π _) ασ
    (thetaFamily_p_frobTheta W S h n) (thetaFamily_p_frobTheta W' S' h' n)
    (thetaFamily_ι_frobTheta W S h n) (thetaFamily_ι_frobTheta W' S' h' n) (hv n)

theorem levelFrob_σ (h : DGeomGaps W S ℓ) (h' : DGeomGaps W' S' ℓ)
    (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1)))
    (hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)) (n : ℕ)
    (L : CentralExt.GraphLevel ((thetaFamilyOf W S h).H n) ((thetaFamilyOf W' S' h').H n) (v n))
    (x : Tor S.J (ℓ ^ (n + 1))) :
    (levelFrob h h' v hv n L).σ (torAct S.π _ x) =
      frobTheta (Wbar W) (σq K) (wbar_map_σq W) (ℓ ^ (n + 1)) (L.σ x) := by
  change frobTheta _ _ _ _ (L.σ ((torFrob W S h _).symm (torFrob W S h _ x))) = _
  rw [AddEquiv.symm_apply_apply]

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

