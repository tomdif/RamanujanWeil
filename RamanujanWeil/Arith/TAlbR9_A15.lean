import RamanujanWeil.Arith.TAlbR8_A14
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IrreducibleCriterion

/-!
# Leaf A15 (albanese): `φ_B : B ⟶ J` is birational

Tower of function fields `K(J) → K(B) → K(X × X)`. The composite is the function-field map of
`Σ_u ≫ φ_B = swap ≫ Σ_aj ≫ ι` (A11/A14), whose image is `K(X × X)^{swap}` (A13b). The image of
`K(B)` lies in `K(X × X)^{swap}` (A14). Hence `K(J) → K(B)` is surjective, so bijective, and a
surjective morphism of integral schemes inducing an isomorphism of function fields is birational.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.TAlbR9

/-! ### Generic lemmas -/

/-- Field tower step: if `as ∘ φs = c`, `Fix ⊆ range c` and `range as ⊆ Fix`, then `φs` is
surjective (since `as` is an injective field map). -/
theorem surjective_of_tower {KJ KB KP : Type*} [Field KJ] [Field KB] [Field KP]
    (φs : KJ →+* KB) (as : KB →+* KP) (c : KJ →+* KP) (hc : as.comp φs = c)
    (Fix : Set KP) (hfix : Fix ⊆ Set.range c) (ha : Set.range as ⊆ Fix) :
    Function.Surjective φs := by
  intro y
  obtain ⟨z, hz⟩ := hfix (ha ⟨y, rfl⟩)
  refine ⟨z, as.injective ?_⟩
  rw [← hz, ← hc, RingHom.comp_apply]

/-- A surjective morphism of integral schemes inducing a bijection on function fields is
birational. -/
theorem isBirational_of_bijective_dominantFunctionFieldMap {Y Z : Scheme.{u}} [IsIntegral Y]
    [IsIntegral Z] (g : Y ⟶ Z) [Surjective g] [IsDominant g]
    (h : Function.Bijective (dominantFunctionFieldMap g)) : IsBirational g := by
  have hgen : g.base (genericPoint Y) = genericPoint Z :=
    ((tfae_isDominant_of_isIntegral g).out 1 2).mp (inferInstance : IsDominant g)
  have key : ∀ (z : Z) (e : g.base (genericPoint Y) = z),
      Function.Bijective ((e ▸ g.stalkMap (genericPoint Y)).hom) →
        IsIso (g.stalkMap (genericPoint Y)) := by
    intro z e hb
    cases e
    exact (ConcreteCategory.isIso_iff_bijective _).mpr hb
  have := key _ hgen h
  exact isBirational_of_isIso_stalkMap_genericPoint g

/-- **Abstract A15.** Let `a : P ⟶ B` be dominant and `φ : B ⟶ J`, with `a ≫ φ = sw ≫ s ≫ i`
where `sw`, `i` are surjective involutions and `s` is surjective. If the image of `K(J)` under `s`
is the `sw`-fixed field of `K(P)` and the image of `K(B)` under `a` is `sw`-fixed, then `φ` is
birational. -/
theorem isBirational_of_comp_eq {P Bs Js : Scheme.{u}} [IsIntegral P] [IsIntegral Bs]
    [IsIntegral Js] (a : P ⟶ Bs) (φ : Bs ⟶ Js) (sw : P ⟶ P) (s : P ⟶ Js) (i : Js ⟶ Js)
    [IsDominant a] [Surjective sw] [Surjective s] [Surjective i]
    (hi : i ≫ i = 𝟙 Js) (e : a ≫ φ = sw ≫ s ≫ i)
    (hfix : Set.range (dominantFunctionFieldMap s) = {x | dominantFunctionFieldMap sw x = x})
    (ha : Set.range (dominantFunctionFieldMap a) ⊆ {x | dominantFunctionFieldMap sw x = x}) :
    IsBirational φ := by
  have : Surjective (a ≫ φ) := by rw [e]; infer_instance
  have : Surjective φ := Surjective.of_comp a φ
  have hc : (dominantFunctionFieldMap a).comp (dominantFunctionFieldMap φ) =
      dominantFunctionFieldMap (a ≫ φ) := (Stacks.Chow.dominantFunctionFieldMap_comp a φ).symm
  have hc2 : dominantFunctionFieldMap (a ≫ φ) = (dominantFunctionFieldMap sw).comp
      ((dominantFunctionFieldMap s).comp (dominantFunctionFieldMap i)) := by
    rw [TAlbR3A13b.dominantFunctionFieldMap_congr e, Stacks.Chow.dominantFunctionFieldMap_comp,
      Stacks.Chow.dominantFunctionFieldMap_comp]
  have hsurj : Function.Surjective (dominantFunctionFieldMap φ) := by
    refine surjective_of_tower _ _ _ hc {x | dominantFunctionFieldMap sw x = x} ?_ ha
    intro x hx
    rw [← hfix] at hx
    obtain ⟨w, rfl⟩ := hx
    refine ⟨dominantFunctionFieldMap i w, ?_⟩
    rw [hc2, RingHom.comp_apply, RingHom.comp_apply,
      TAlbR3A13b.dominantFunctionFieldMap_invol i hi]
    have : dominantFunctionFieldMap s w ∈ Set.range (dominantFunctionFieldMap s) := ⟨w, rfl⟩
    rw [hfix] at this
    exact this
  exact isBirational_of_bijective_dominantFunctionFieldMap φ
    ⟨(dominantFunctionFieldMap φ).injective, hsurj⟩

/-! ### Leaf A15 -/

section Theta

open RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ RamanujanWeil.Arith.TAlbR2
  RamanujanWeil.Arith.TAlbR4 RamanujanWeil.Arith.TAlbR5 RamanujanWeil.Arith.TAlbR6
  RamanujanWeil.Arith.TAlbR7 RamanujanWeil.Arith.TAlbR3A13b RamanujanWeil.Arith.TAlbR8
  Stacks.PicardFunctor

set_option linter.unusedSectionVars false

attribute [local instance] isAbelianVariety_jacobian

variable {K : Type u} [Field K] [Fintype K]
  {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B] [IsCommMonObj B]
  [IsAbelianVariety (AlgebraicClosure K) B] (T : ThetaCurveGeom B)
  (S : BigFppfSite.{u}) (hX : S.Contains T.X)
  (hk : S.Contains (Spec (.of (AlgebraicClosure K)))) (f : S.obj hX ⟶ S.obj hk)
  (hf : S.inclusion.map f = T.incl ≫ B.hom)
  [IsCurve (AlgebraicClosure K) (S.inclusion.map f)]
  [GeometricallyIrreducible (S.inclusion.map f)] [Smooth (S.inclusion.map f)]
  [IsProper (S.inclusion.map f)] [IsProjectiveVariety (AlgebraicClosure K) (S.inclusion.map f)]
  [(picardFunctor S hX hk f).IsRepresentable]
  (L₀ : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
  (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)

/-- **Leaf A15**: for an abelian surface `B` (`dim B = 2`), given leaf A10's conclusion `hD`,
the map `φ_B : B ⟶ J` is birational. -/
theorem isBirational_phiB (hB : Stacks.Groupoids.abelianVarietyDimension B = 2)
    (hD : DifferenceMapDivisor T S hX hk f hf L₀ hL) :
    IsBirational (phiB S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL
      (curveToB T S hX hk f hf)).left := by
  have hg : genus (S.inclusion.map f) = 2 := by rw [hf]; exact T.genus_eq
  have : IsIntegral B.left :=
    (inferInstance : IsAbelianVariety (AlgebraicClosure K) B).toIsProperVariety.toIsVariety.toIsIntegral
  have := TAlbR7A13b.isIntegral_jacobian S hX hk f T.σ (hσf T S hX hk f hf)
  have := isDominant_sumU T S hX hk f hf L₀ hL hB hD
  have := TAlbR7A13b.surjective_sumAbel S hX hk f T.σ (hσf T S hX hk f hf) hg
  have : IsIso (swap (curveOver S hX hk f)).left :=
    ⟨⟨(swap (curveOver S hX hk f)).left,
      by rw [← Over.comp_left, swap_swap, Over.id_left],
      by rw [← Over.comp_left, swap_swap, Over.id_left]⟩⟩
  have : IsIso ι[(jacobianGrp S hX hk f T.σ (hσf T S hX hk f hf)).X].left :=
    ⟨⟨ι[(jacobianGrp S hX hk f T.σ (hσf T S hX hk f hf)).X].left,
      by rw [← Over.comp_left, ι_comp_ι, Over.id_left],
      by rw [← Over.comp_left, ι_comp_ι, Over.id_left]⟩⟩
  have e : sumU T S hX hk f hf ≫
        phiB S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL (curveToB T S hX hk f hf) =
      swap (curveOver S hX hk f) ≫ TAlbR7A13b.sumAbel S hX hk f T.σ (hσf T S hX hk f hf) ≫
        ι[(jacobianGrp S hX hk f T.σ (hσf T S hX hk f hf)).X] := by
    rw [sumU_comp_phiB T S hX hk f hf L₀ hL hD, ← Hom.inv_def, GrpObj.comp_inv,
      MonObj.comp_mul, ← Category.assoc, ← Category.assoc, lift_fst, lift_snd, mul_inv_rev]
  have e' := congrArg CommaMorphism.left e
  simp only [Over.comp_left] at e'
  exact isBirational_of_comp_eq _ _ _ _ _
    (by rw [← Over.comp_left, ι_comp_ι, Over.id_left]) e'
    (TAlbR7A13b.range_sumAbel_eq_swap_fixed S hX hk f T.σ (hσf T S hX hk f hf) hg)
    (range_sumU_subset_swap_fixed T S hX hk f hf L₀ hL hB hD)

end Theta


end RamanujanWeil.Arith.TAlbR9
