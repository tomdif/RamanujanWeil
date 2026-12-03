import RamanujanWeil.Arith.OffChart
import RamanujanWeil.Arith.TransAssembly
import RamanujanWeil.Arith.B3Degree
import RamanujanWeil.Arith.PoleBoundCurve
import RamanujanWeil.Arith.Genus2HypUniqueCurve

/-!
# Pole orders of `x` and `y` at the origin of `E_W` (bridge B3, part 3)

Through `Ψ : k̄(W) ≃ k̄(E_W)`:
* regular functions `r ∈ k̄[W]` have order `≥ 0` at every closed point of the chart
  (`ord_Ψ_nonneg`);
* `ord_O(x) ≥ −2` and `ord_O(y) ≥ −3` (`ord_O_genX`, `ord_O_genY`), by the pole bound
  `Σ ord_P(t) ≤ [F : k̄(t)]` with `t = x⁻¹, y⁻¹` and `[F : k̄(x)] ≤ 2`, `[F : k̄(y)] ≤ 3`.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WeierstrassCurve
  WeierstrassCurve.Affine Polynomial Order IntermediateField
open scoped IntermediateField

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open RamanujanWeil.Ihara RamanujanWeil.ChartBaseChange RamanujanWeil.ChartPoints
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.ValGeo
open RamanujanWeil.ChartOrder Stacks.Zeta
open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K] (W₀ : WeierstrassCurve K) [W₀.IsElliptic]

local notation "k̄" => AlgebraicClosure K

/-- The Stacks constants of `k̄(E_W)` are `cE`. -/
instance isProper_gw : IsProper (Jac.gw W₀) :=
  inferInstanceAs (IsProper (pullback.snd (projectionOf W₀)
    (Stacks.Frobenius.specAlgebraMap K (AlgebraicClosure K))))

lemma ffAlg_algebraMap (c : k̄) :
    @algebraMap k̄ (Jac.Ew W₀).functionField _ _ (ffAlg (Jac.gw W₀)) c = cE W₀ c := rfl

/-- `Ψ` as a `k̄`-algebra isomorphism. -/
def ΨA : letI := ffAlg (Jac.gw W₀); Kf (Wbar W₀) ≃ₐ[k̄] (Jac.Ew W₀).functionField :=
  letI := ffAlg (Jac.gw W₀)
  AlgEquiv.ofRingEquiv (f := Ψ W₀) fun c => (Ψ_const W₀ c).trans (ffAlg_algebraMap W₀ c).symm

lemma ΨA_apply (f : Kf (Wbar W₀)) : letI := ffAlg (Jac.gw W₀); ΨA W₀ f = Ψ W₀ f := rfl

/-- Degrees of simple extensions transport along algebra isomorphisms. -/
lemma finrank_adjoin_map {F L L' : Type*} [Field F] [Field L] [Field L'] [Algebra F L]
    [Algebra F L'] (e : L ≃ₐ[F] L') (s : L) :
    Module.finrank F⟮e s⟯ L' = Module.finrank F⟮s⟯ L := by
  have hmap : (F⟮s⟯).map (e : L →ₐ[F] L') = F⟮e s⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  let i : F⟮s⟯ ≃+* F⟮e s⟯ :=
    ((IntermediateField.equivMap F⟮s⟯ (e : L →ₐ[F] L')).trans
      (IntermediateField.equivOfEq hmap)).toRingEquiv
  exact (Algebra.finrank_eq_of_equiv_equiv i e.toRingEquiv (by ext; rfl)).symm

/-- `k̄⟮t⁻¹⟯ = k̄⟮t⟯`. -/
lemma adjoin_inv {F L : Type*} [Field F] [Field L] [Algebra F L] (t : L) : F⟮t⁻¹⟯ = F⟮t⟯ :=
  le_antisymm
    (IntermediateField.adjoin_simple_le_iff.2 (inv_mem (IntermediateField.mem_adjoin_simple_self F t)))
    (IntermediateField.adjoin_simple_le_iff.2 (by
      simpa using inv_mem (IntermediateField.mem_adjoin_simple_self F t⁻¹)))

/-! ### Orders at chart points -/

/-- A closed point of `E_W` in the chart comes from a nonzero prime. -/
lemma ne_bot_of_closed {y : Spec (.of (RC W₀))} (hy : IsClosed ({(jC W₀).base y} : Set (Jac.Ew W₀))) :
    y.asIdeal ≠ ⊥ := by
  have hc : IsClosed ({y} : Set (Spec (.of (RC W₀)))) := by
    have h := hy.preimage (jC W₀).base.hom.continuous
    have he : (jC W₀).base ⁻¹' {(jC W₀).base y} = {y} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact (jC W₀).isOpenEmbedding.injective.eq_iff
    rwa [he] at h
  have hmax := (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).1 hc
  intro h0
  rw [h0] at hmax
  exact not_isField_RC W₀ (Ring.isField_iff_maximal_bot.2 hmax)

/-- **Regular functions have order `≥ 0` at chart points.** -/
theorem ord_Ψ_nonneg (r : Rg (Wbar W₀)) (y : Spec (.of (RC W₀))) (hy : y.asIdeal ≠ ⊥) :
    0 ≤ (Jac.Ew W₀).ord (Ψ W₀ (algebraMap _ (Kf (Wbar W₀)) r)) ((jC W₀).base y) := by
  by_cases hr : r = 0
  · subst hr
    rw [map_zero, map_zero, Scheme.ord_zero]
    rfl
  rw [← Stacks.Chow.ord_dominantFunctionFieldMap_of_isOpenImmersion (jC W₀)]
  change 0 ≤ (Spec (.of (RC W₀))).ord (Φ W₀ (Ψ W₀ _)) y
  rw [Φ_Ψ, Θ_algebraMap]
  have hcoh := RamanujanWeil.ChartClassGroup.coheight_eq_one y hy
  rw [Scheme.le_ord_iff hcoh (gl_ne_zero hr), ordHom_spec_global y hy hcoh r hr]
  have h1 := (toHeightOne y hy).intValuation_le_one r
  have hpos : 0 < (toHeightOne y hy).intValuation r :=
    zero_lt_iff.2 (IsDedekindDomain.HeightOneSpectrum.intValuation_ne_zero _ _ hr)
  simpa using one_le_inv_iff₀.2 ⟨hpos, h1⟩

/-! ### Orders at the origin -/

/-- The origin as a closed point. -/
def Opt : ClosedPoint (Jac.Ew W₀) :=
  ⟨(Jac.zeroPt W₀).base (IsLocalRing.closedPoint _),
    (secPt (Jac.zeroPt W₀) (pullback.lift_snd _ _ _)).2⟩

lemma ord_inv (x : Jac.Ew W₀) {u : (Jac.Ew W₀).functionField} (hu : u ≠ 0) :
    (Jac.Ew W₀).ord u⁻¹ x = -(Jac.Ew W₀).ord u x := by
  have := Scheme.ord_mul (x := x) hu (inv_ne_zero hu)
  rw [mul_inv_cancel₀ hu, Stacks.BombieriStepanov.scheme_ord_one] at this
  omega

/-- The pole bound at the origin: `ord_O(Ψ s) ≥ −d` when `[k̄(W) : k̄(s)] ≤ d`. -/
theorem ord_O_ge {s : Kf (Wbar W₀)} (hs : Transcendental k̄ s) {d : ℕ}
    (hd : Module.finrank k̄⟮s⟯ (Kf (Wbar W₀)) ≤ d) (hpos0 : 0 < Module.finrank k̄⟮s⟯ (Kf (Wbar W₀))) :
    -(d : ℤ) ≤ (Jac.Ew W₀).ord (Ψ W₀ s) (Opt W₀).1 := by
  letI := ffAlg (Jac.gw W₀)
  set u := Ψ W₀ s with hudef
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hs (isAlgebraic_zero)
  have hu0 : u ≠ 0 := (map_ne_zero_iff _ (Ψ W₀).injective).2 hs0
  by_cases hpos : 0 < (Jac.Ew W₀).ord u⁻¹ (Opt W₀).1
  · have htr : Transcendental k̄ u⁻¹ := by
      intro h
      apply hs
      have h' : IsAlgebraic k̄ (ΨA W₀ s) := IsAlgebraic.inv_iff.1 h
      exact (isAlgebraic_algHom_iff (ΨA W₀ : Kf (Wbar W₀) →ₐ[k̄] (Jac.Ew W₀).functionField)
        (ΨA W₀).injective).1 h'
    have : FiniteDimensional k̄⟮u⁻¹⟯ (Jac.Ew W₀).functionField :=
      Module.finite_of_finrank_pos (by
        rw [adjoin_inv, show u = ΨA W₀ s from rfl, finrank_adjoin_map]; exact hpos0)
    have hb := RamanujanWeil.PoleBound.sum_ord_le_finrank (Jac.gw W₀) htr (RamanujanWeil.HypUnique.algebraMap_mem_placeRing (Jac.gw W₀))
      {Opt W₀} (by simpa using hpos)
    have hf : Module.finrank k̄⟮u⁻¹⟯ (Jac.Ew W₀).functionField =
        Module.finrank k̄⟮s⟯ (Kf (Wbar W₀)) := by
      rw [adjoin_inv, show u = ΨA W₀ s from rfl, finrank_adjoin_map]
    rw [Finset.sum_singleton, ord_inv W₀ _ hu0, hf] at hb
    omega
  · rw [ord_inv W₀ _ hu0] at hpos
    omega

theorem ord_O_genX : -2 ≤ (Jac.Ew W₀).ord (Ψ W₀ (genX (Wbar W₀))) (Opt W₀).1 := by
  exact_mod_cast ord_O_ge W₀ (transcendental_genX (Wbar W₀)) (finrank_adjoin_genX_le (Wbar W₀))
    (finrank_adjoin_genX_pos (Wbar W₀))

theorem ord_O_genY : -3 ≤ (Jac.Ew W₀).ord (Ψ W₀ (genY (Wbar W₀))) (Opt W₀).1 := by
  exact_mod_cast ord_O_ge W₀ (transcendental_genY (Wbar W₀)) (finrank_adjoin_genY_le (Wbar W₀))
    (finrank_adjoin_genY_pos (Wbar W₀))

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge
