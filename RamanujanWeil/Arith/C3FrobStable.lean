import RamanujanWeil.Arith.C2ThetaPsi
import RamanujanWeil.Arith.C3ZeroTwist
import RamanujanWeil.Arith.C3StableSub
import RamanujanWeil.Arith.C3TwistTransl
import RamanujanWeil.Arith.DeuringG7FrobCentralEpi

/-!
# C3 — `ThetaFrobStableΨ`

A theta curve of a twist-stable principal polarization has a `ψ`-stable translate: Lang gives
`y` with `π(y)·y⁻¹ = c` where `ψ^*L ≅ t_c^*L`; then `φ = t_y ≫ ψ ≫ t_y⁻¹` has `φ^*L ≅ L`, so
`φ⁻¹Θ = Θ` (`comap_zeroScheme_eq_of_iso`) and `φ` restricts to `Θ` (`exists_restrict_iso`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

open RamanujanWeil.Arith.Deuring.Geom RamanujanWeil.Arith.Deuring.Geom.Jac
  Stacks.Groupoids RamanujanWeil.Arith.Deuring.Descent

variable {K : Type u} [Field K] [Fintype K]

theorem transl_eq_translate {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B]
    [IsCommMonObj B] (b : Pt B) : transl b = (G6.translate b).hom := by
  change 𝟙 B * (toUnit B ≫ b) = (toUnit B ≫ b) * 𝟙 B
  exact mul_comm _ _

theorem levelTransl_eq_translate {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B]
    [IsCommMonObj B] (b : Pt B) : LevelDescent.transl b = (G6.translate b).hom := rfl

theorem translate_one_hom' {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B]
    [IsCommMonObj B] : (G6.translate (1 : Pt B)).hom = 𝟙 B := by
  change (toUnit B ≫ 1) * 𝟙 B = 𝟙 B
  rw [MonObj.comp_one, one_mul]

/-- `t_y ≫ ψ ≫ t_y⁻¹ = t_w ≫ ψ` with `w = y · (y⁻¹ π)`. -/
theorem conj_twist_eq {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B] [IsCommMonObj B]
    (πB : B ⟶ B) [IsMonHom πB] [Epi πB.left] (ψ : B.left ≅ B.left) (hψ : IsTwist πB ψ)
    (y : Pt B) :
    (G6.translate y).hom.left ≫ ψ.hom ≫ (G6.translate y⁻¹).hom.left =
      (G6.translate (y * (y⁻¹ ≫ πB))).hom.left ≫ ψ.hom := by
  rw [← ThetaJ.translate_comp_twist πB ψ hψ y⁻¹, G6.translate_mul_hom, Over.comp_left, Category.assoc]

/-- **`ThetaFrobStableΨ` holds.** -/
theorem thetaFrobStableΨ : ThetaFrobStableΨ K := by
  intro B _ _ πB _ ψ hψ _ hLang T hT
  letI : B.left.Over (Spec (.of (AlgebraicClosure K))) := ⟨B.hom⟩
  obtain ⟨L, hLinv, hamp, hfin, hcompat, t, ht0, b, j, hincl⟩ := hT
  obtain ⟨c, ⟨e⟩⟩ := hcompat ψ hψ
  haveI hFE : Epi (FX B) := FrobCentral.absFrobEpi K B
  haveI : Epi πB.left := by
    have : πB.left = FX B ≫ inv ψ.hom := by rw [← hψ.π_ψ, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
    rw [this]; infer_instance
  obtain ⟨y, hy⟩ := hLang c
  -- the conjugated twist
  set τ := (G6.translate y).hom.left with hτ
  set τi := (G6.translate y⁻¹).hom.left with hτi
  have hτinv : τ ≫ τi = 𝟙 _ := by
    rw [hτ, hτi, ← Over.comp_left, ← G6.translate_mul_hom, mul_inv_cancel, translate_one_hom',
      Over.id_left]
  have hτinv' : τi ≫ τ = 𝟙 _ := by
    rw [hτ, hτi, ← Over.comp_left, ← G6.translate_mul_hom, inv_mul_cancel, translate_one_hom',
      Over.id_left]
  haveI : IsIso τ := ⟨⟨τi, hτinv, hτinv'⟩⟩
  haveI : IsIso τi := ⟨⟨τ, hτinv', hτinv⟩⟩
  set φ := τ ≫ ψ.hom ≫ τi with hφ
  set w := y * (y⁻¹ ≫ πB) with hw
  have hφeq : φ = (G6.translate w).hom.left ≫ ψ.hom := conj_twist_eq πB ψ hψ y
  have hwc : (G6.translate w).hom.left ≫ (LevelDescent.transl c).left = 𝟙 _ := by
    rw [levelTransl_eq_translate, ← Over.comp_left, ← G6.translate_mul_hom]
    have : w * c = 1 := by
      rw [hw, ← hy, GrpObj.inv_comp]
      rw [show y * (y ≫ πB)⁻¹ * ((y ≫ πB) * y⁻¹) = (y * y⁻¹) * ((y ≫ πB)⁻¹ * (y ≫ πB)) by
        ac_rfl, mul_inv_cancel, inv_mul_cancel, one_mul]
    rw [this, translate_one_hom', Over.id_left]
  let tw := (G6.translate w).hom.left
  let E : (Scheme.Modules.pullback φ).obj L ≅ (Scheme.Modules.pullback (𝟙 B.left)).obj L :=
    (Scheme.Modules.pullbackCongr hφeq).app L ≪≫
      ((Scheme.Modules.pullbackComp tw ψ.hom).app L).symm ≪≫
      (Scheme.Modules.pullback tw).mapIso e ≪≫
      (Scheme.Modules.pullbackComp tw (LevelDescent.transl c).left).app L ≪≫
      (Scheme.Modules.pullbackCongr hwc).app L
  haveI := hLinv
  have hcom : (RamanujanWeil.C3.ZS B.left L t).comap φ = RamanujanWeil.C3.ZS B.left L t := by
    have := RamanujanWeil.C3.comap_zeroScheme_eq_of_iso (AlgebraicClosure K) L hfin φ (𝟙 _) E t
      ht0
    rwa [Scheme.IdealSheafData.comap_id] at this
  obtain ⟨Ψ₀, hΨ₀i, hΨ₀⟩ := RamanujanWeil.C3.exists_restrict_iso _ φ hcom
  set iZ := (Stacks.RegularSectionSequence.zeroScheme B.left L t).subschemeι
  have hτB : ∀ a : Pt B, (transl a).left ≫ B.hom = B.hom := fun a => Over.w (transl a)
  have hy' : (transl y).left = τ := by rw [transl_eq_translate]
  have hB : (j.hom ≫ iZ ≫ (transl y).left) ≫ B.hom = T.incl ≫ B.hom := by
    rw [hincl]
    simp only [Category.assoc, hτB]
  refine ⟨{
    X := T.X
    incl := j.hom ≫ iZ ≫ (transl y).left
    isTheta := ⟨L, hLinv, hamp, hfin, t, ht0, y, j, rfl⟩
    isCurve := by rw [hB]; exact T.isCurve
    geomIrred := by rw [hB]; exact T.geomIrred
    smooth := by rw [hB]; exact T.smooth
    proper := by rw [hB]; exact T.proper
    projVar := by rw [hB]; exact T.projVar
    projMor := by rw [hB]; exact T.projMor
    genus_eq := by rw [hB]; exact T.genus_eq
    σ := T.σ
    hσ := by rw [hB]; exact T.hσ }, j.hom ≫ Ψ₀ ≫ j.inv, inferInstance, ?_⟩
  change (j.hom ≫ Ψ₀ ≫ j.inv) ≫ j.hom ≫ iZ ≫ (transl y).left =
    (j.hom ≫ iZ ≫ (transl y).left) ≫ ψ.hom
  rw [hy']
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hΨ₀, hφ]
  simp only [Category.assoc, hτinv', Category.comp_id]

end RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ


namespace RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

/-- **Deligne's bound from `LevelSectionDescentTw`, `ThetaDichotomyΨ` and `ThetaAlbanese`**
(`ThetaFrobStableΨ` is proved). -/
theorem deligneBound_of_three (h : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 1 ≤ n →
      letI : Fintype (GaloisField p n) := Fintype.ofFinite _
      LevelDescent.LevelSectionDescentTw (GaloisField p n) ∧
      ThetaDichotomyΨ (GaloisField p n) ∧ ThetaAlbanese (GaloisField p n)) :
    RamanujanTau.DeligneBound :=
  deligneBound_of_thetaΨ fun p _ n hn => by
    letI : Fintype (GaloisField p n) := Fintype.ofFinite _
    obtain ⟨hL, hΘ, hJ⟩ := h p n hn
    exact ⟨hL, hΘ, thetaFrobStableΨ, hJ⟩

end RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

