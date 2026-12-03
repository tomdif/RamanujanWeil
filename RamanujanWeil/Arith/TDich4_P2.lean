import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.GenericRank
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVariety

/-!
# Leaf P2 — the degree formula `(f^*L)^n = deg f · L^n` for a finite locally free surjection

Let `k` be a field, `p : X ⟶ Spec k` a proper variety of dimension `n`, and `f : Y ⟶ X` a
surjective morphism, finite locally free of rank `r`, with `Y` again a variety over `k` (via
`f ≫ p`).  For every invertible `𝒪_X`-module `L`,

`(f^*L · ⋯ · f^*L · Y) = r · (L · ⋯ · L · X)`.

This is [Stacks, Tag 0BEX] (`selfIntersectionNumber_pullback_of_isFinite`, itself Tag 0BET with
`i = 𝟙`) combined with `rank = degreeOver` for a finite locally free dominant morphism of integral
schemes (`Stacks.Morphisms.eq_degreeOver_of_isFiniteLocallyFreeOfRank`).

The surface statement `selfInt_pullback` is the case `n = 2` with the family `![f^*L, f^*L]`,
for an isogeny-type morphism `f : A ⟶ B` in `Over (Spec k)`.
-/

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

namespace RamanujanWeil.Arith.TDich4

/-- **Degree formula, scheme version.** For `f : Y ⟶ X` surjective and finite locally free of
rank `r` over a proper variety `X` of dimension `n`:
`(f^*L)^n · Y = r · (L^n · X)`. -/
theorem selfIntersection_pullback_of_finiteLocallyFreeOfRank (k : Type u) [Field k]
    {Y X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProperVariety k p] (f : Y ⟶ X)
    [Surjective f] (r : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f r]
    [IsVariety k (f ≫ p)] [IsProper (f ≫ p)] (n : ℕ)
    (hX : topologicalKrullDim X = (n : WithBot ℕ∞))
    (hY : topologicalKrullDim Y ≤ (n : WithBot ℕ∞)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    intersectionNumber k (f ≫ p) (𝟙 Y) n hY (fun _ => (Scheme.Modules.pullback f).obj L) =
      (r : ℤ) * intersectionNumber k p (𝟙 X) n hX.le (fun _ => L) := by
  have hfin : IsFinite f :=
    ((Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation f).1
      (Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree f r)).1
  have hr : r = degreeOver f := Stacks.Morphisms.eq_degreeOver_of_isFiniteLocallyFreeOfRank f r
  have h := selfIntersectionNumber_pullback_of_isFinite k p f n hX L
  rw [selfIntersectionNumber_eq_intersectionNumber,
    selfIntersectionNumber_eq_intersectionNumber] at h
  rw [hr]
  exact h

/-- Generic form over an arbitrary structure map `q` of `Y` with `f ≫ p = q`. -/
theorem selfIntersection_pullback_of_finiteLocallyFreeOfRank' (k : Type u) [Field k]
    {Y X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProperVariety k p]
    (q : Y ⟶ Spec (.of k)) [IsVariety k q] [IsProper q] (f : Y ⟶ X) (hf : f ≫ p = q)
    [Surjective f] (r : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f r] (n : ℕ)
    (hX : topologicalKrullDim X ≤ (n : WithBot ℕ∞))
    (hX' : topologicalKrullDim X = (n : WithBot ℕ∞))
    (hY : topologicalKrullDim Y ≤ (n : WithBot ℕ∞)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    intersectionNumber k q (𝟙 Y) n hY (fun _ => (Scheme.Modules.pullback f).obj L) =
      (r : ℤ) * intersectionNumber k p (𝟙 X) n hX (fun _ => L) := by
  subst hf
  exact selfIntersection_pullback_of_finiteLocallyFreeOfRank k p f r n hX' hY L

/-- The two-term family `![M, M]` is the constant family. -/
theorem vec_two_eq_const {α : Type*} (M : α) : ![M, M] = fun _ : Fin 2 => M := by
  funext j; fin_cases j <;> rfl

/-- The family `![M, M]` of an invertible module consists of invertible modules. -/
instance isInvertible_vecTwo {X : Scheme.{u}} (M : X.Modules)
    [h : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] (j : Fin 2) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (![M, M] j) := by
  fin_cases j <;> exact h

/-- Intersection numbers only depend on the family (instance arguments are proofs). -/
theorem intersectionNumber_congr_fam (k : Type u) [Field k] {X Z : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p] (i : Z ⟶ X) [IsClosedImmersion i] (n : ℕ)
    (hd : topologicalKrullDim Z ≤ (n : WithBot ℕ∞)) (M M' : Fin n → X.Modules)
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M j)]
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M' j)] (h : M = M') :
    intersectionNumber k p i n hd M = intersectionNumber k p i n hd M' := by
  subst h; rfl

/-- **Leaf P2: `(f^*L)² = deg f · L²`** for a surjective, finite locally free morphism
`f : A ⟶ B` of rank `d` in `Over (Spec k)`, `B` a proper variety of dimension 2 and `A` a
proper variety (e.g. an isogeny of abelian surfaces). -/
theorem selfInt_pullback (k : Type u) [Field k] {A B : Over (Spec (.of k))}
    [IsVariety k A.hom] [IsProper A.hom] [IsProperVariety k B.hom] (f : A ⟶ B)
    [Surjective f.left] (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f.left d]
    (hB : topologicalKrullDim B.left = ((2 : ℕ) : WithBot ℕ∞))
    (hA : topologicalKrullDim A.left ≤ ((2 : ℕ) : WithBot ℕ∞)) (L : B.left.Modules)
    [SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 L] :
    intersectionNumber k A.hom (𝟙 _) 2 hA
        ![(Scheme.Modules.pullback f.left).obj L, (Scheme.Modules.pullback f.left).obj L] =
      (d : ℤ) * intersectionNumber k B.hom (𝟙 _) 2 hB.le ![L, L] := by
  rw [intersectionNumber_congr_fam k A.hom (𝟙 _) 2 hA _ _ (vec_two_eq_const _),
    intersectionNumber_congr_fam k B.hom (𝟙 _) 2 hB.le _ _ (vec_two_eq_const _)]
  exact selfIntersection_pullback_of_finiteLocallyFreeOfRank' k B.hom A.hom f.left (Over.w f)
    d 2 hB.le hB hA L

/-- **Leaf P2 for abelian surfaces.** -/
theorem selfInt_pullback_abelian (k : Type u) [Field k] {A B : Over (Spec (.of k))}
    [GrpObj A] [GrpObj B] [IsAbelianVariety k A] [IsAbelianVariety k B] (f : A ⟶ B)
    [Surjective f.left] (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f.left d]
    (hB : topologicalKrullDim B.left = ((2 : ℕ) : WithBot ℕ∞))
    (hA : topologicalKrullDim A.left ≤ ((2 : ℕ) : WithBot ℕ∞)) (L : B.left.Modules)
    [SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatSheaf.2 L] :
    intersectionNumber k A.hom (𝟙 _) 2 hA
        ![(Scheme.Modules.pullback f.left).obj L, (Scheme.Modules.pullback f.left).obj L] =
      (d : ℤ) * intersectionNumber k B.hom (𝟙 _) 2 hB.le ![L, L] :=
  selfInt_pullback k f d hB hA L

end RamanujanWeil.Arith.TDich4

