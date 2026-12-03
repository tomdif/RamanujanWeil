import RamanujanWeil.Arith.TAlb1_A1
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafPullback
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeIdealSheaf

/-!
# TAlbR2 / A2 — `ψ^* L₀ ≅ L₀` for a `ψ`-stable theta curve

Let `X = Z(s₀) ⊆ B` be the zero scheme of a nonzero section of an invertible `L₀` on the
integral scheme `B`, and `ψ` an automorphism of `B` with `ψ(X) = X` (i.e. `Ψ ≫ ι = ι ≫ ψ` with
`Ψ` an isomorphism). Then `Z(s₀).comap ψ = Z(s₀)`, so
`ψ^*L₀ ≅ ψ^* 𝒪(Z) ≅ 𝒪(ψ⁻¹ Z) = 𝒪(Z) ≅ L₀` (Stacks 01X0, 0C4U).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory Opposite
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

open RamanujanWeil.Arith.Deuring.Geom

/-- If `α ≫ f = f ≫ φ` with `α` an isomorphism, then `ker f` is stable under `map φ`. -/
theorem ker_map_eq_of_comm {X Y : Scheme.{u}} (f : X ⟶ Y) (α : X ⟶ X) [IsIso α] (φ : Y ⟶ Y)
    (h : α ≫ f = f ≫ φ) : f.ker.map φ = f.ker := by
  rw [Scheme.IdealSheafData.map_ker, ← h, Scheme.Hom.ker_comp_of_isIso]

/-- An ideal sheaf stable under `map` of an automorphism and of its inverse is stable under
`comap`. -/
theorem comap_eq_of_map_eq {Y : Scheme.{u}} (I : Y.IdealSheafData) (φ : Y ≅ Y)
    (h₁ : I.map φ.hom = I) (h₂ : I.map φ.inv = I) : I.comap φ.hom = I := by
  apply le_antisymm
  · exact Scheme.IdealSheafData.le_map_iff_comap_le.mp h₁.ge
  · have h₃ : I.comap φ.inv ≤ I := Scheme.IdealSheafData.le_map_iff_comap_le.mp h₂.ge
    calc I = I.comap (φ.hom ≫ φ.inv) := by
            rw [φ.hom_inv_id, Scheme.IdealSheafData.comap_id]
      _ = (I.comap φ.inv).comap φ.hom := Scheme.IdealSheafData.comap_comp _ _ _
      _ ≤ I.comap φ.hom := Scheme.IdealSheafData.comap_mono φ.hom h₃

/-- Equal effective Cartier divisors have isomorphic invertible sheaves. -/
theorem nonempty_invertibleSheaf'_iso_of_eq {Y : Scheme.{u}} {E E' : Y.IdealSheafData}
    [Stacks.Divisors.IsEffectiveCartierDivisor E] [Stacks.Divisors.IsEffectiveCartierDivisor E']
    (h : E = E') :
    Nonempty (Stacks.Divisors.invertibleSheaf' E ≅ Stacks.Divisors.invertibleSheaf' E') := by
  subst h
  exact ⟨Iso.refl _⟩

/-- **Generic A2.** An invertible module with a section whose zero scheme is an effective
Cartier divisor stable under `comap ψ` is isomorphic to its pullback along `ψ`. -/
theorem nonempty_pullback_iso_of_comap_zeroScheme_eq {Y : Scheme.{u}} (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L] (s : Γ(L, ⊤))
    [hE : Stacks.Divisors.IsEffectiveCartierDivisor (zeroScheme Y L s)] (ψ : Y ⟶ Y)
    (h : (zeroScheme Y L s).comap ψ = zeroScheme Y L s) :
    Nonempty ((Scheme.Modules.pullback ψ).obj L ≅ L) := by
  have hr : IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property
      (Stacks.Divisors.sectionsOfTop L s) :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Y L _).1
      (by rw [Stacks.Divisors.sectionsOfTop_eval_top]; exact hE)
  have e1 := invertibleSheafIsoZeroSchemeOfIsRegularSection L _ hr
  rw [Stacks.Divisors.sectionsOfTop_eval_top] at e1
  have : Stacks.Divisors.IsPullbackDefined ψ (zeroScheme Y L s) :=
    Stacks.Divisors.isEffectiveCartierDivisor_of_eq h
  exact ⟨(Scheme.Modules.pullback ψ).mapIso e1 ≪≫
    Stacks.Divisors.invertibleSheafPullbackIso ψ _ ≪≫
    eqToIso (congrArg Stacks.Divisors.invertibleSheaf' h) ≪≫ e1.symm⟩

variable {K : Type u} [Field K] [Fintype K]

omit [Fintype K] in
/-- **`ψ(Z(s₀)) = Z(s₀)`.** If `ι = j ≫ (Z(s₀) ↪ B)` and `Ψ ≫ ι = ι ≫ ψ` with `Ψ` an
isomorphism, then `ψ⁻¹(Z(s₀)) = Z(s₀)` as closed subschemes. -/
theorem ThetaCurveGeom.zeroScheme_comap_eq {B : Over (Spec (.of (AlgebraicClosure K)))}
    [GrpObj B] (T : ThetaCurveGeom B) (L₀ : B.left.Modules) (s₀ : Γ(L₀, ⊤))
    (j : T.X ≅ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subscheme)
    (hj : T.incl = j.hom ≫ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subschemeι)
    (ψ : B.left ≅ B.left) {Ψ : T.X ⟶ T.X} [IsIso Ψ] (h : Ψ ≫ T.incl = T.incl ≫ ψ.hom) :
    (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).comap ψ.hom =
      Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀ := by
  have hk : T.incl.ker = Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀ := by
    rw [hj, Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]
  have h' : inv Ψ ≫ T.incl = T.incl ≫ ψ.inv := by
    rw [IsIso.inv_comp_eq, reassoc_of% h, ψ.hom_inv_id, Category.comp_id]
  rw [← hk]
  exact comap_eq_of_map_eq _ ψ (ker_map_eq_of_comm _ Ψ _ h) (ker_map_eq_of_comm _ (inv Ψ) _ h')

/-- **A2 (`psiPullbackIso`): `ψ^* L₀ ≅ L₀`.** Let `B` be an abelian variety over `K̄`, `T` a
theta curve presented (as in A1, `ThetaCurveGeom.exists_zeroScheme_eq`) as `ι = j ≫ (Z(s₀) ↪ B)`
for a nonzero section `s₀` of an invertible `L₀`, and `ψ` an automorphism of `B` with
`Ψ ≫ ι = ι ≫ ψ` for an isomorphism `Ψ` of `T.X`. Then `ψ^* L₀ ≅ L₀`. -/
theorem ThetaCurveGeom.psi_pullback_iso {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B]
    [AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) B] (T : ThetaCurveGeom B)
    (L₀ : B.left.Modules) (hL₀ : Stacks.Ample.IsInvertibleModule B.left L₀) (s₀ : Γ(L₀, ⊤))
    (hs₀ : s₀ ≠ 0) (j : T.X ≅ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subscheme)
    (hj : T.incl = j.hom ≫ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subschemeι)
    (ψ : B.left ≅ B.left) {Ψ : T.X ⟶ T.X} [IsIso Ψ] (h : Ψ ≫ T.incl = T.incl ≫ ψ.hom) :
    Nonempty ((Scheme.Modules.pullback ψ.hom).obj L₀ ≅ L₀) := by
  have : AlgebraicGeometry.SheafOfModules.IsInvertible B.left.sheaf.obj
      B.left.ringCatSheaf.property L₀ := hL₀
  have : IsIntegral B.left := GeometricallyIntegral.isIntegral_of_subsingleton B.hom
  have := isEffectiveCartierDivisor_zeroScheme_of_ne_zero L₀ s₀ hs₀
  exact nonempty_pullback_iso_of_comap_zeroScheme_eq L₀ s₀ ψ.hom
    (T.zeroScheme_comap_eq L₀ s₀ j hj ψ h)

/-- **A1 + A2 packaged.** A `ψ`-stable theta curve in an abelian variety is the zero scheme of a
nonzero section `s₀` of an invertible `L₀` with `ψ^* L₀ ≅ L₀`. -/
theorem ThetaCurveGeom.exists_zeroScheme_psi_pullback_iso
    {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B] [IsCommMonObj B]
    [AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) B] (T : ThetaCurveGeom B)
    (ψ : B.left ≅ B.left) {Ψ : T.X ⟶ T.X} [IsIso Ψ] (h : Ψ ≫ T.incl = T.incl ≫ ψ.hom) :
    letI : B.left.Over (Spec (.of (AlgebraicClosure K))) := ⟨B.hom⟩
    ∃ (L₀ : B.left.Modules) (_ : Stacks.Ample.IsInvertibleModule B.left L₀) (s₀ : Γ(L₀, ⊤))
      (_ : s₀ ≠ 0) (j : T.X ≅ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subscheme),
      T.incl = j.hom ≫ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subschemeι ∧
      Nonempty ((Scheme.Modules.pullback ψ.hom).obj L₀ ≅ L₀) := by
  obtain ⟨L₀, hL₀, s₀, hs₀, j, hj⟩ := T.exists_zeroScheme_eq
  exact ⟨L₀, hL₀, s₀, hs₀, j, hj, T.psi_pullback_iso L₀ hL₀ s₀ hs₀ j hj ψ h⟩

end RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ
