import RamanujanWeil.Arith.TAlbR7_A11

/-!
# Leaf A17 (ThetaAlbanese): `φ_B : B ⟶ J` is surjective

`u = curveToB : X ⟶ B` (A4), `φ_B = phiB … u : B ⟶ J` (A7), `aj : X ⟶ J` the Abel–Jacobi map.

* On `K̄`-points: by A13a every point `j` of `J` has `j⁻¹ = aj(x) · aj(y)`; by A11
  (`u ≫ φ_B = aj⁻¹`) and A7 (`φ_B` is a homomorphism), `φ_B(u(y) · u(x)) = aj(y)⁻¹ aj(x)⁻¹ = j`
  (`surjective_phiB_points`).
* As a morphism of schemes: `B` is proper and `J` separated over `K̄`, so `φ_B` is proper and its
  image is closed. It contains every closed point of `J` (closed points are `K̄`-points, `J`
  locally of finite type over the algebraically closed `K̄`), and these are dense (`J` is
  Jacobson), so the image is all of `J` (`surjective_phiB`).

A11 is proved modulo A10, so leaf A10's conclusion `hD : DifferenceMapDivisor …` is carried as an
explicit hypothesis.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.TAlbR8

/-! ### Generic lemmas -/

section Generic

variable {C : Type*} [Category C] [CartesianMonoidalCategory C]

/-- Group-object form of the A17 argument on points: if `u ≫ φ = aj⁻¹`, `φ` is a homomorphism and
every point is a product of two `aj`-points, then `φ` is surjective on points. -/
theorem exists_comp_eq_of_sum {P X B J : C} [GrpObj B] [GrpObj J] (u : X ⟶ B) (φ : B ⟶ J)
    [IsMonHom φ] (aj : X ⟶ J) (hu : u ≫ φ = aj⁻¹)
    (hsum : ∀ j : P ⟶ J, ∃ x y : P ⟶ X, j = (x ≫ aj) * (y ≫ aj)) (j : P ⟶ J) :
    ∃ b : P ⟶ B, b ≫ φ = j := by
  obtain ⟨x, y, h⟩ := hsum j⁻¹
  refine ⟨(y ≫ u) * (x ≫ u), ?_⟩
  rw [MonObj.mul_comp, Category.assoc, Category.assoc, hu, GrpObj.comp_inv, GrpObj.comp_inv,
    ← mul_inv_rev, ← h, inv_inv]

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- A morphism `φ : B ⟶ J` of `k`-schemes, `k` algebraically closed, with `B` proper and `J`
separated and locally of finite type, which is surjective on `k`-points, is surjective. -/
theorem surjective_of_points {B J : Over (Spec (.of k))} [IsProper B.hom] [IsSeparated J.hom]
    [LocallyOfFiniteType J.hom] (φ : B ⟶ J)
    (h : ∀ j : 𝟙_ (Over (Spec (.of k))) ⟶ J, ∃ b : 𝟙_ (Over (Spec (.of k))) ⟶ B, b ≫ φ = j) :
    Function.Surjective φ.left := by
  have hw : φ.left ≫ J.hom = B.hom := Over.w φ
  have : IsProper (φ.left ≫ J.hom) := hw ▸ inferInstance
  have : IsProper φ.left := IsProper.of_comp φ.left J.hom
  have hcl : IsClosed (Set.range φ.left) := φ.left.isClosedMap.isClosed_range
  have : JacobsonSpace J.left := LocallyOfFiniteType.jacobsonSpace J.hom
  have hcp : closedPoints J.left ⊆ Set.range φ.left := by
    intro x hx
    obtain ⟨b, hb⟩ := h (Over.homMk (pointOfClosedPoint J.hom x hx)
      (by simpa using pointOfClosedPoint_comp J.hom x hx))
    have e := congrArg (fun r => r.left (IsLocalRing.closedPoint k)) hb
    simp only [Over.comp_left, Over.homMk_left] at e
    rw [← pointOfClosedPoint_apply J.hom x hx (IsLocalRing.closedPoint k), ← e]
    exact ⟨_, rfl⟩
  have huniv : Set.range φ.left = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← closure_closedPoints]
    exact closure_minimal hcp hcl
  exact Set.range_eq_univ.mp huniv

end Generic

/-! ### Leaf A17 -/

section Theta

open RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ RamanujanWeil.Arith.TAlbR2
  RamanujanWeil.Arith.TAlbR4 RamanujanWeil.Arith.TAlbR5 RamanujanWeil.Arith.TAlbR6
  RamanujanWeil.Arith.TAlbR7 Stacks.PicardFunctor

set_option linter.unusedSectionVars false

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

/-- **A17 on points**: every `K̄`-point of `J` is `φ_B` of a `K̄`-point of `B`. -/
theorem surjective_phiB_points (hD : DifferenceMapDivisor T S hX hk f hf L₀ hL)
    (j : 𝟙_ (Over (Spec (.of (AlgebraicClosure K)))) ⟶
      (jacobianGrp S hX hk f T.σ (hσf T S hX hk f hf)).X) :
    ∃ b : 𝟙_ (Over (Spec (.of (AlgebraicClosure K)))) ⟶ B,
      b ≫ phiB S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL (curveToB T S hX hk f hf) = j := by
  have hg : genus (S.inclusion.map f) = 2 := by rw [hf]; exact T.genus_eq
  exact exists_comp_eq_of_sum (curveToB T S hX hk f hf) _ _
    (curveToB_comp_phiB T S hX hk f hf L₀ hL hD)
    (fun j => TAlbR2A13a.surjective_sumAbel S hX hk f T.σ (hσf T S hX hk f hf) hg j) j

/-- **Leaf A17: `φ_B : B ⟶ J` is surjective** (as a morphism of schemes), given leaf A10's
conclusion `hD`. -/
theorem surjective_phiB (hD : DifferenceMapDivisor T S hX hk f hf L₀ hL) :
    Function.Surjective
      (phiB S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL (curveToB T S hX hk f hf)).left := by
  have hJ := isAbelianVariety_jacobian S hX hk f T.σ (hσf T S hX hk f hf)
  have : IsProper (jacobianGrp S hX hk f T.σ (hσf T S hX hk f hf)).X.hom :=
    hJ.toIsProperVariety.toIsProper
  have : IsProper B.hom := (inferInstance : IsAbelianVariety _ B).toIsProperVariety.toIsProper
  exact surjective_of_points _ (surjective_phiB_points T S hX hk f hf L₀ hL hD)

/-- **Leaf A17**, in the `AlgebraicGeometry.Surjective` morphism-property form. -/
theorem surjective_phiB' (hD : DifferenceMapDivisor T S hX hk f hf L₀ hL) :
    AlgebraicGeometry.Surjective
      (phiB S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL (curveToB T S hX hk f hf)).left :=
  ⟨surjective_phiB T S hX hk f hf L₀ hL hD⟩

end Theta

end RamanujanWeil.Arith.TAlbR8
