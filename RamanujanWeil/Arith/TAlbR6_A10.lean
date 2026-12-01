import RamanujanWeil.Arith.TAlb1_A1
import RamanujanWeil.Arith.TAlbR2_A4
import RamanujanWeil.Arith.TAlbR3_A5
import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.SeesawPoints

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj


/-!
# Leaf A10 (ThetaAlbanese): the difference-map divisor on `X × X` — PARTIAL

`D(a, b) = ι(b) · u(a)⁻¹ : X ×_K̄ X ⟶ B` (`u = curveToB`, leaf A4). The first factor `a` is the
fibre coordinate of `picardAt S hX hk f (curveObj …)`, the second factor `b` is the base.

STATEMENT CORRECTION. The JSON statement uses `D = fst ≫ ι * (snd ≫ u)⁻¹` with the library's
`[Δ] + [{σ} × X]` and "a family over the first factor". In the library convention the base is the
SECOND factor, and with that `D` the residual horizontal divisor is `{ι_hyp(σ)} × X` (hyperelliptic
conjugate of `σ`), not `{σ} × X`. The faithful version is `DifferenceMapDivisor`, with the factors
swapped, `D(a, b) = ι b · u(a)⁻¹`. Then `D(σ, b) = ι b ∈ X` and `D(b, b) = ι σ ∈ X`. The only vertical
component is `X × {ι_hyp σ}`, which is a base pullback.

Proved (standard axioms):
* `diag_comp_differenceMap`, `const_comp_differenceMap`: `D ∘ Δ = ι σ` and `D(σ, ·) = ι`.
* `zeroScheme_differenceMap_le_diagonal`, `zeroScheme_differenceMap_le_constant`:
  `Z(D^* s₀) ⊇ Δ` and `Z(D^* s₀) ⊇ {σ} × X`, as ideal sheaves on `X ×_K̄ X`.
* `differenceMapDivisor_of_fibres`: A10 follows from (i) the residual class
  `Q(D) − [Δ] − [{σ} × X]` having degree-zero fibres and (ii) its restriction to every
  `X × {b}`, `b` a `K̄`-point, being `0` (seesaw at rational points).

Missing: (i) and (ii) (see `differenceMapDivisor_of_fibres`).
-/

universe u

noncomputable section

namespace RamanujanWeil.Arith.TAlbR6

open RamanujanWeil.Arith.TAlbR2

section Generic

variable {S₀ : Scheme.{u}} {C B : Over S₀} [GrpObj B] [IsCommMonObj B]
  (i : C ⟶ B) (x : 𝟙_ (Over S₀) ⟶ B)

/-- The difference map `D(a, b) = i(b) · u(a)⁻¹` on `C × C`, `u = i · x⁻¹`. -/
def diffMap : C ⊗ C ⟶ B := snd C C ≫ i * (fst C C ≫ pointedMap i x)⁻¹

theorem diag_comp_diffMap : lift (𝟙 C) (𝟙 C) ≫ diffMap i x = toUnit C ≫ x := by
  rw [diffMap, MonObj.comp_mul, GrpObj.comp_inv, lift_snd_assoc, lift_fst_assoc,
    Category.id_comp, Category.id_comp, pointedMap, mul_inv_rev, inv_inv, mul_left_comm,
    mul_inv_cancel, _root_.mul_one]

theorem const_comp_diffMap (p : 𝟙_ (Over S₀) ⟶ C) (hp : p ≫ i = x) :
    lift (toUnit C ≫ p) (𝟙 C) ≫ diffMap i x = i := by
  rw [diffMap, MonObj.comp_mul, GrpObj.comp_inv, lift_snd_assoc, lift_fst_assoc,
    Category.id_comp, Category.assoc,
    comp_pointedMap i x p (by rw [hp, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]),
    MonObj.comp_one, inv_one, _root_.mul_one]

end Generic

/-- If `g ≫ φ` factors through the closed subscheme `Z`, then `φ⁻¹(Z) ⊇ im g`, i.e.
`Z.comap φ ≤ ker g`. -/
theorem comap_le_ker_of_fac {W Y V : Scheme.{u}} (Z : Y.IdealSheafData) (φ : W ⟶ Y)
    (g : V ⟶ W) (h : V ⟶ Z.subscheme) (H : g ≫ φ = h ≫ Z.subschemeι) :
    Z.comap φ ≤ g.ker := by
  rw [← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map_ker, H]
  calc Z = Z.subschemeι.ker := (Scheme.IdealSheafData.ker_subschemeι Z).symm
    _ ≤ (h ≫ Z.subschemeι).ker := Scheme.Hom.le_ker_comp _ _


/-- The graph of a relative point is the `.left` of `lift x (𝟙 _)`. -/
theorem pointGraph_eq_lift_left {S₀ : Scheme.{u}} (X T : Over S₀) (x : T ⟶ X) :
    Stacks.Hilbert.pointGraph X T x = (lift x (𝟙 T)).left := rfl

section Theta

open RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ Stacks.PicardFunctor RamanujanWeil.Arith.TAlbR3

variable {K : Type u} [Field K] [Fintype K]
  {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B] [IsCommMonObj B] (T : ThetaCurveGeom B)
  (S : BigFppfSite.{u}) (hX : S.Contains T.X)
  (hk : S.Contains (Spec (.of (AlgebraicClosure K)))) (f : S.obj hX ⟶ S.obj hk)
  (hf : S.inclusion.map f = T.incl ≫ B.hom)

/-- **The difference map** `D(a, b) = ι(b) · u(a)⁻¹ : X ×_K̄ X ⟶ B`, with `u = curveToB` the
pointed curve map of leaf A4 (`u = ι · (ι σ)⁻¹`). The first factor `a` is the fibre coordinate
of the family `X ×_K̄ T ⟶ T` (`T = X`, the second factor) in the convention of `picardAt`. -/
abbrev differenceMap : curveOver S hX hk f ⊗ curveOver S hX hk f ⟶ B :=
  diffMap (inclOver T S hX hk f hf) (basePt T)

theorem differenceMap_def : differenceMap T S hX hk f hf =
    snd _ _ ≫ inclOver T S hX hk f hf * (fst _ _ ≫ curveToB T S hX hk f hf)⁻¹ := rfl

/-- `D(b, b) = ι σ`: the diagonal is sent to the constant point `ι σ`. -/
theorem diag_comp_differenceMap :
    lift (𝟙 _) (𝟙 _) ≫ differenceMap T S hX hk f hf = toUnit _ ≫ basePt T :=
  diag_comp_diffMap _ _

/-- The constant point `c ↦ σ` of the curve over `K̄` is `toUnit ≫ basePoint`. -/
theorem constantPoint_eq :
    constantPoint S hX hk f T.σ (hσf T S hX hk f hf) = toUnit _ ≫ basePoint T S hX hk f hf := by
  ext; rfl

/-- `D(σ, b) = ι b`: on `{σ} × X` the difference map is the embedding. -/
theorem const_comp_differenceMap :
    lift (toUnit _ ≫ basePoint T S hX hk f hf) (𝟙 _) ≫ differenceMap T S hX hk f hf =
      inclOver T S hX hk f hf :=
  const_comp_diffMap _ _ _ (by ext; rfl)

variable [IsCurve (AlgebraicClosure K) (S.inclusion.map f)]
  [GeometricallyIrreducible (S.inclusion.map f)] [Smooth (S.inclusion.map f)]
  [IsProper (S.inclusion.map f)] [IsProjectiveVariety (AlgebraicClosure K) (S.inclusion.map f)]
  [(picardFunctor S hX hk f).IsRepresentable]

section Vanish

variable (L₀ : B.left.Modules)
  [SheafOfModules.IsInvertible B.left.sheaf.obj B.left.ringCatSheaf.property L₀]
  (s₀ : Γ(L₀, ⊤))
  (j : T.X ≅ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subscheme)
  (hj : T.incl = j.hom ≫ (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀).subschemeι)

include hj in
/-- **`D^* s₀` vanishes on the diagonal**: `Z(D^* s₀) ⊇ Δ`, as ideal sheaves on `X ×_K̄ X`
(`Δ` is the divisor of the library's `diagonalFamily`). -/
theorem zeroScheme_differenceMap_le_diagonal :
    Stacks.RegularSectionSequence.zeroScheme _
        ((Scheme.Modules.pullback (differenceMap T S hX hk f hf).left).obj L₀)
        (pullbackGlobalSections (differenceMap T S hX hk f hf).left L₀ s₀) ≤
      (diagonalFamily S hX hk f).ideal := by
  refine (Stacks.Divisors.zeroScheme_pullback (differenceMap T S hX hk f hf).left L₀ s₀).le.trans ?_
  refine comap_le_ker_of_fac (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀) _ _
    ((curveOver S hX hk f).hom ≫ T.σ ≫ j.hom) ?_
  rw [pointGraph_eq_lift_left, ← Over.comp_left, diag_comp_differenceMap, Over.comp_left]
  change (curveOver S hX hk f).hom ≫ T.σ ≫ T.incl = _
  rw [hj, Category.assoc, Category.assoc]

include hj in
/-- **`D^* s₀` vanishes on `{σ} × X`**: `Z(D^* s₀) ⊇ {σ} × X`, as ideal sheaves on `X ×_K̄ X`
(`{σ} × X` is the divisor of the library's `constantFamily`). -/
theorem zeroScheme_differenceMap_le_constant :
    Stacks.RegularSectionSequence.zeroScheme _
        ((Scheme.Modules.pullback (differenceMap T S hX hk f hf).left).obj L₀)
        (pullbackGlobalSections (differenceMap T S hX hk f hf).left L₀ s₀) ≤
      (constantFamily S hX hk f T.σ (hσf T S hX hk f hf)).ideal := by
  refine (Stacks.Divisors.zeroScheme_pullback (differenceMap T S hX hk f hf).left L₀ s₀).le.trans ?_
  refine comap_le_ker_of_fac (Stacks.RegularSectionSequence.zeroScheme B.left L₀ s₀) _ _
    j.hom ?_
  rw [pointGraph_eq_lift_left, constantPoint_eq T S hX hk f hf, ← Over.comp_left,
    const_comp_differenceMap]
  exact hj

end Vanish

/-- The diagonal class `[Δ]` on `X ×_K̄ X` (`diagCurveP` of `ThetaPolarization`). -/
abbrev diagP : picardAt S hX hk f (curveObj S hX hk f) :=
  (diagonalFamily S hX hk f).picardClass

/-- The class `[{σ} × X]` on `X ×_K̄ X` (`constCurveP` of `ThetaPolarization`). -/
abbrev constP : picardAt S hX hk f (curveObj S hX hk f) :=
  (constantFamily S hX hk f T.σ (hσf T S hX hk f hf)).picardClass

omit [Fintype K] in
/-- The class `Q(D) = [D^* L₀]` of the difference map, on `X ×_K̄ X` viewed as the family
`picardAt S hX hk f (curveObj …)` over the second factor. -/
abbrev classQD (L₀ : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
    (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀) :
    picardAt S hX hk f (curveObj S hX hk f) :=
  classQ B L₀ hL (Additive.ofMul (differenceMap T S hX hk f hf))

/-- The residual class `Q(D) − [Δ] − [{σ} × X]` on `X ×_K̄ X`. -/
abbrev residualClass (L₀ : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
    (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀) :
    picardAt S hX hk f (curveObj S hX hk f) :=
  classQD T S hX hk f hf L₀ hL - diagP T S hX hk f - constP T S hX hk f hf

/-- **Leaf A10 (statement, library convention).** `Q(D) = [Δ] + [{σ} × X] + pr^* N` on
`X ×_K̄ X`, `D(a, b) = ι b · u(a)⁻¹`, as a family over the second factor `b`. -/
def DifferenceMapDivisor (L₀ : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
    (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀) : Prop :=
  ∃ N : Stacks.Picard.ofScheme
      ((BigFppfOver.toScheme S (Spec (.of (AlgebraicClosure K))) hk).obj (curveObj S hX hk f)),
    classQD T S hX hk f hf L₀ hL =
      diagP T S hX hk f + constP T S hX hk f hf +
        Stacks.Picard.schemePullbackClass (baseChangeProj S hX hk f (curveObj S hX hk f)) N

omit [Fintype K] in
/-- **A10 reduced to fibres (seesaw at rational points).** If the residual class
`Q(D) − [Δ] − [{σ} × X]` has degree-zero fibres and restricts to `0` on `X × {b}` for every
`K̄`-point `b`, then A10 holds. -/
theorem differenceMapDivisor_of_fibres
    [IsReduced ((Over.post (X := S.obj hk) S.inclusion).obj (curveObj S hX hk f)).left]
    [LocallyOfFiniteType ((Over.post (X := S.obj hk) S.inclusion).obj (curveObj S hX hk f)).hom]
    (L₀ : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
    (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)
    (hdeg : HasDegreeZero S hX hk f T.σ (hσf T S hX hk f hf) (curveObj S hX hk f)
      (residualClass T S hX hk f hf L₀ hL))
    (h0 : ∀ g : baseObj S hk ⟶ curveObj S hX hk f,
      picardMap S hX hk f g (residualClass T S hX hk f hf L₀ hL) = 0) :
    DifferenceMapDivisor T S hX hk f hf L₀ hL := by
  obtain ⟨N, hN⟩ := exists_eq_schemePullbackClass_of_points S hX hk f T.σ (hσf T S hX hk f hf)
    (curveObj S hX hk f) _ hdeg h0
  refine ⟨N, ?_⟩
  rw [hN, residualClass, sub_sub]
  exact (add_sub_cancel _ _).symm


end Theta

end RamanujanWeil.Arith.TAlbR6
