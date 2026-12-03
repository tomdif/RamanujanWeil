import RamanujanWeil.Arith.DeuringG7DGeomTrans

/-!
# C4 — a coefficient automorphism acting on the function field

For a field automorphism `σ` of `F` fixing the coefficients of `W`, `σ` acts on `F[E]` and `F(E)`
fixing `x, y` (`frobR`, `frobK`).
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

universe u

variable {F : Type u} [Field F] (W : Affine F) [W.IsElliptic] [DecidableEq F]

/-- The Weierstrass polynomial of `W⁄F`. -/
abbrev wpoly : F[X][X] := (W⁄F).polynomial

variable (σ : F →+* F) (hσ : (wpoly W).map (mapRingHom σ) = wpoly W)

include hσ in
theorem eval₂_root_wpoly :
    (wpoly W).eval₂ ((AdjoinRoot.of (wpoly W)).comp (mapRingHom σ)) (AdjoinRoot.root (wpoly W))
      = 0 := by
  rw [← Polynomial.eval₂_map, hσ, AdjoinRoot.eval₂_root]

/-- **`σ` on `F[E]`**, fixing `x, y`. -/
def frobR : Rg W →+* Rg W :=
  AdjoinRoot.lift ((AdjoinRoot.of (wpoly W)).comp (mapRingHom σ)) (AdjoinRoot.root (wpoly W))
    (eval₂_root_wpoly W σ hσ)

theorem frobR_of (p : F[X]) :
    frobR W σ hσ (AdjoinRoot.of _ p) = AdjoinRoot.of _ (p.map σ) := by
  unfold frobR; rw [AdjoinRoot.lift_of]; rfl

theorem frobR_root : frobR W σ hσ (AdjoinRoot.root _) = AdjoinRoot.root _ := by
  unfold frobR; rw [AdjoinRoot.lift_root]

theorem frobR_xR : frobR W σ hσ (xR W) = xR W := by
  rw [frobR_of, Polynomial.map_X]

theorem frobR_yR : frobR W σ hσ (yR W) = yR W := frobR_root W σ hσ

theorem frobR_C (a : F) :
    frobR W σ hσ (algebraMap F (Rg W) a) = algebraMap F (Rg W) (σ a) := by
  change frobR W σ hσ (AdjoinRoot.of _ (C a)) = AdjoinRoot.of _ (C (σ a))
  rw [frobR_of, Polynomial.map_C]

/-- Composites of `frobR` compose the automorphisms. -/
theorem frobR_comp (τ : F →+* F) (hτ : (wpoly W).map (mapRingHom τ) = wpoly W) :
    (frobR W σ hσ).comp (frobR W τ hτ) =
      frobR W (σ.comp τ) (by
        have e : mapRingHom (σ.comp τ) = (mapRingHom σ).comp (mapRingHom τ) := by
          ext <;> simp [Polynomial.map_map]
        rw [e, ← Polynomial.map_map, hτ, hσ]) := by
  apply AdjoinRoot.ringHom_ext
  · ext p
    · simp only [RingHom.comp_apply, frobR_of]
      congr 1
      simp
    · simp only [RingHom.comp_apply, frobR_of, Polynomial.map_X]
  · simp only [RingHom.comp_apply, frobR_root]

theorem frobR_id (h : (wpoly W).map (mapRingHom (RingHom.id F)) = wpoly W) :
    frobR W (RingHom.id F) h = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · ext p
    · simp only [RingHom.comp_apply, frobR_of, RingHom.id_apply]; simp
    · simp only [RingHom.comp_apply, frobR_of, Polynomial.map_X, RingHom.id_apply]
  · simp only [RingHom.comp_apply, frobR_root, RingHom.id_apply]

theorem frobR_eq_id (τ : F →+* F) (h : (wpoly W).map (mapRingHom τ) = wpoly W)
    (hτ : τ = RingHom.id F) (x : Rg W) : frobR W τ h x = x := by
  subst hτ
  rw [frobR_id]; rfl

variable (e : F ≃+* F) (he : (wpoly W).map (mapRingHom (e : F →+* F)) = wpoly W)

include he in
theorem wpoly_symm : (wpoly W).map (mapRingHom (e.symm : F →+* F)) = wpoly W := by
  conv_lhs => rw [← he]
  rw [Polynomial.map_map]
  have : (mapRingHom (e.symm : F →+* F)).comp (mapRingHom (e : F →+* F)) = RingHom.id _ := by
    ext <;> simp [Polynomial.map_map]
  rw [this, Polynomial.map_id]

theorem frobR_injective : Function.Injective (frobR W (e : F →+* F) he) := by
  have h := frobR_comp W (e.symm : F →+* F) (wpoly_symm W e he) (e : F →+* F) he
  have hid : (e.symm : F →+* F).comp (e : F →+* F) = RingHom.id F := by ext; simp
  intro a b hab
  have := congrArg (frobR W (e.symm : F →+* F) (wpoly_symm W e he)) hab
  rw [← RingHom.comp_apply, ← RingHom.comp_apply, h] at this
  have key : ∀ x, frobR W ((e.symm : F →+* F).comp (e : F →+* F))
      (by
        have e' : mapRingHom ((e.symm : F →+* F).comp (e : F →+* F)) =
            (mapRingHom (e.symm : F →+* F)).comp (mapRingHom (e : F →+* F)) := by
          ext <;> simp [Polynomial.map_map]
        rw [e', ← Polynomial.map_map, he, wpoly_symm W e he]) x = x := by
    intro x
    exact frobR_eq_id W _ _ hid x
  rwa [key, key] at this

/-- **`σ` on `F(E)`**, fixing `x, y`. -/
def frobK : Kf W →+* Kf W :=
  IsFractionRing.lift (A := Rg W) (K := Kf W) (g := (algebraMap (Rg W) (Kf W)).comp
    (frobR W (e : F →+* F) he))
    ((IsFractionRing.injective (Rg W) (Kf W)).comp (frobR_injective W e he))

theorem frobK_algebraMap (r : Rg W) :
    frobK W e he (algebraMap (Rg W) (Kf W) r) = algebraMap _ _ (frobR W (e : F →+* F) he r) :=
  IsFractionRing.lift_algebraMap _ r

theorem frobK_genX : frobK W e he (genX W) = genX W := by
  rw [genX, frobK_algebraMap, frobR_xR]

theorem frobK_genY : frobK W e he (genY W) = genY W := by
  rw [genY, frobK_algebraMap, frobR_yR]

theorem frobK_const (a : F) :
    frobK W e he (algebraMap F (Kf W) a) = algebraMap F (Kf W) (e a) := by
  rw [IsScalarTower.algebraMap_apply F (Rg W) (Kf W), frobK_algebraMap, frobR_C,
    ← IsScalarTower.algebraMap_apply]
  rfl

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

