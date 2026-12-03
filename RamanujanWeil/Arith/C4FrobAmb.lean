import RamanujanWeil.Arith.C4FrobRR

/-!
# C4 — the coefficient Frobenius on `K(E)^× ⋊ E(F)` and on the theta groups
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine RamanujanWeil.C4

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

universe u

variable {F : Type u} [Field F] (W : Affine F) [W.IsElliptic] [DecidableEq F]
  (e : F ≃+* F) (hW : WeierstrassCurve.map W (e : F →+* F) = W)

/-- **Frobenius on the ambient group** `(u, P) ↦ (φ u, σ P)`. -/
def frobAmb : Amb W →* Amb W :=
  SemidirectProduct.map (Units.map (φK W e hW).toMonoidHom)
    (AddMonoidHom.toMultiplicative (σPt W e hW)) (fun P => by
      ext u
      change φK W e hW (trans W P.toAdd u) = trans W (σPt W e hW P.toAdd) (φK W e hW u)
      exact RingHom.congr_fun (frobK_trans W e hW P.toAdd) u)

theorem frobAmb_left (g : Amb W) :
    ((frobAmb W e hW g).left : Kf W) = φK W e hW g.left := rfl

theorem frobAmb_right (g : Amb W) :
    (frobAmb W e hW g).right.toAdd = σPt W e hW g.right.toAdd := rfl

/-- `θ_{φ g} ∘ φ = φ ∘ θ_g`. -/
theorem thetaAct_frobAmb (g : Amb W) (v : Kf W) :
    thetaAct W (frobAmb W e hW g) (φK W e hW v) = φK W e hW (thetaAct W g v) := by
  rw [thetaAct_apply, thetaAct_apply, frobAmb_left, frobAmb_right, map_mul]
  congr 1
  exact (RingHom.congr_fun (frobK_trans W e hW g.right.toAdd) v).symm

include hW in
theorem map_symm_eq : WeierstrassCurve.map W (e.symm : F →+* F) = W := by
  conv_lhs => rw [← hW]
  rw [WeierstrassCurve.map_map]
  have : (e.symm : F →+* F).comp (e : F →+* F) = RingHom.id F := by ext; simp
  rw [this]; exact WeierstrassCurve.map_id W

/-- `φ_{e⁻¹} ∘ φ_e = id` on `F(E)`. -/
theorem φK_symm_φK (v : Kf W) :
    φK W e.symm (map_symm_eq W e hW) (φK W e hW v) = v := by
  have h : (φK W e.symm (map_symm_eq W e hW)).comp (φK W e hW) = RingHom.id _ := by
    apply IsFractionRing.ringHom_ext (A := Rg W)
    intro r
    simp only [RingHom.comp_apply, RingHom.id_apply]
    change frobK W e.symm _ (frobK W e _ (algebraMap _ _ r)) = _
    rw [frobK_algebraMap, frobK_algebraMap, ← RingHom.comp_apply (frobR W _ _), frobR_comp,
      frobR_eq_id W _ _ (by ext; simp)]
  exact RingHom.congr_fun h v

theorem φK_bijective : Function.Bijective (φK W e hW) := by
  refine ⟨fun a b hab => ?_, fun v => ?_⟩
  · rw [← φK_symm_φK W e hW a, hab, φK_symm_φK]
  · refine ⟨φK W e.symm (map_symm_eq W e hW) v, ?_⟩
    have := φK_symm_φK W e.symm (map_symm_eq W e hW) v
    simpa using this

/-- **`φ(L(N·O)) = L(N·O)`** as sets. -/
theorem φK_image_rrSpace (N : ℕ) : φK W e hW '' (rrSpace W N : Set (Kf W)) = rrSpace W N := by
  refine Set.Subset.antisymm ?_ fun v hv => ?_
  · rintro _ ⟨w, hw, rfl⟩; exact φK_mem_rrSpace W e hW hw
  · refine ⟨φK W e.symm (map_symm_eq W e hW) v, φK_mem_rrSpace W e.symm _ hv, ?_⟩
    simpa using φK_symm_φK W e.symm (map_symm_eq W e hW) v

/-- **Frobenius preserves theta groups.** -/
theorem frobAmb_mem_thetaGroup (N : ℕ) {g : Amb W} (hg : g ∈ thetaGroup W (rrSpace W N)) :
    frobAmb W e hW g ∈ thetaGroup W (rrSpace W N) := by
  change (rrSpace W N).map (thetaAct W g) = rrSpace W N at hg
  change (rrSpace W N).map (thetaAct W (frobAmb W e hW g)) = rrSpace W N
  apply SetLike.coe_injective
  rw [Submodule.map_coe, ← φK_image_rrSpace W e hW N, ← Set.image_comp]
  have : thetaAct W (frobAmb W e hW g) ∘ φK W e hW = φK W e hW ∘ thetaAct W g :=
    funext (thetaAct_frobAmb W e hW g)
  rw [this, Set.image_comp, ← Submodule.map_coe, hg]

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

