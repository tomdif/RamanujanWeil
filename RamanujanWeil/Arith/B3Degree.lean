import RamanujanWeil.Arith.DeuringG7HeisEval

/-!
# Degrees of `F(W)` over `F(x)` and `F(y)` (bridge B3, part 2)

* `adjoin_genX_genY`: `x, y` generate the function field;
* `finrank_adjoin_genX_le`: `[F(W) : F(x)] ≤ 2` (`y` is a root of a monic quadratic);
* `finrank_adjoin_genY_le`: `[F(W) : F(y)] ≤ 3` (`x` is a root of a monic cubic);
* `transcendental_genY`.
-/

universe u

open WeierstrassCurve WeierstrassCurve.Affine Polynomial IntermediateField
open scoped IntermediateField Classical

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

variable {F : Type u} [Field F] (W : Affine F) [W.IsElliptic]

/-- The Weierstrass relation between `x` and `y` in `F(W)`. -/
theorem genY_relation :
    genY W ^ 2 + algebraMap F (Kf W) W.a₁ * genX W * genY W + algebraMap F (Kf W) W.a₃ * genY W =
      genX W ^ 3 + algebraMap F (Kf W) W.a₂ * genX W ^ 2 + algebraMap F (Kf W) W.a₄ * genX W +
        algebraMap F (Kf W) W.a₆ := by
  have h := (equation_iff _ _).1 (equation_gen W)
  simpa using h

/-- **`x, y` generate `F(W)`.** -/
theorem adjoin_genX_genY : F⟮genX W, genY W⟯ = ⊤ := by
  rw [eq_top_iff]
  intro f _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Rg W) f
  have hR : ∀ r : Rg W, algebraMap (Rg W) (Kf W) r ∈ F⟮genX W, genY W⟯ := by
    intro r
    have hr : r ∈ Algebra.adjoin F ({xR W, yR W} : Set (Rg W)) := by
      rw [adjoin_xR_yR]; trivial
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact subset_adjoin F _ (Set.mem_insert _ _)
      · exact subset_adjoin F _ (Set.mem_insert_of_mem _ rfl)
    | algebraMap c =>
      rw [← IsScalarTower.algebraMap_apply]
      exact _root_.algebraMap_mem _ c
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  exact div_mem (hR a) (hR b)

/-- `finrank E L ≤ d` when `L = E⟮s⟯` and `s` is a root of a nonzero polynomial of degree `≤ d`. -/
lemma finrank_le_of_adjoin_eq_top {E L : Type*} [Field E] [Field L] [Algebra E L] {s : L}
    (hs : E⟮s⟯ = ⊤) {p : E[X]} (hp : p.Monic) (hps : aeval s p = 0) {d : ℕ}
    (hd : p.natDegree ≤ d) : 0 < Module.finrank E L ∧ Module.finrank E L ≤ d := by
  have hint : IsIntegral E s := ⟨p, hp, hps⟩
  rw [← IntermediateField.finrank_top', ← hs, IntermediateField.adjoin.finrank hint]
  have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E s hp.ne_zero hps)
  exact ⟨minpoly.natDegree_pos hint, by omega⟩

/-- **`[F(W) : F(x)] ≤ 2`.** -/
theorem finrank_adjoin_genX : 0 < Module.finrank F⟮genX W⟯ (Kf W) ∧
    Module.finrank F⟮genX W⟯ (Kf W) ≤ 2 := by
  set E := F⟮genX W⟯
  set gx : E := AdjoinSimple.gen F (genX W)
  have htop : E⟮genY W⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective F
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact adjoin_genX_genY W
  set c : F →+* E := algebraMap F E
  let p : E[X] := X ^ 2 + C (c W.a₁ * gx + c W.a₃) * X -
    C (gx ^ 3 + c W.a₂ * gx ^ 2 + c W.a₄ * gx + c W.a₆)
  have hp : p.Monic := by
    unfold p
    monicity!
  have hps : aeval (genY W) p = 0 := by
    have h := genY_relation W
    simp only [p, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
    simp only [c, gx, IntermediateField.algebraMap_apply, AdjoinSimple.coe_gen,
      IntermediateField.coe_algebraMap_apply]
    linear_combination h
  exact finrank_le_of_adjoin_eq_top htop hp hps (by unfold p; compute_degree)

/-- `x` is a root of a monic cubic over `F(y)`. -/
theorem exists_cubic_genX : ∃ p : F⟮genY W⟯[X], p.Monic ∧ aeval (genX W) p = 0 ∧ p.natDegree ≤ 3 := by
  set E := F⟮genY W⟯
  set gy : E := AdjoinSimple.gen F (genY W)
  set c : F →+* E := algebraMap F E
  let p : E[X] := X ^ 3 + C (c W.a₂) * X ^ 2 + C (c W.a₄ - c W.a₁ * gy) * X +
    C (c W.a₆ - gy ^ 2 - c W.a₃ * gy)
  refine ⟨p, by unfold p; monicity!, ?_, by unfold p; compute_degree⟩
  have h := genY_relation W
  simp only [p, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
  simp only [c, gy, IntermediateField.algebraMap_apply, AdjoinSimple.coe_gen,
    IntermediateField.coe_algebraMap_apply]
  linear_combination -h

/-- **`[F(W) : F(y)] ≤ 3`.** -/
theorem finrank_adjoin_genY : 0 < Module.finrank F⟮genY W⟯ (Kf W) ∧
    Module.finrank F⟮genY W⟯ (Kf W) ≤ 3 := by
  have htop : (F⟮genY W⟯)⟮genX W⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective F
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union, Set.pair_comm]
    exact adjoin_genX_genY W
  obtain ⟨p, hp, hps, hd⟩ := exists_cubic_genX W
  exact finrank_le_of_adjoin_eq_top htop hp hps hd

theorem finrank_adjoin_genX_le : Module.finrank F⟮genX W⟯ (Kf W) ≤ 2 := (finrank_adjoin_genX W).2
theorem finrank_adjoin_genY_le : Module.finrank F⟮genY W⟯ (Kf W) ≤ 3 := (finrank_adjoin_genY W).2
theorem finrank_adjoin_genX_pos : 0 < Module.finrank F⟮genX W⟯ (Kf W) := (finrank_adjoin_genX W).1
theorem finrank_adjoin_genY_pos : 0 < Module.finrank F⟮genY W⟯ (Kf W) := (finrank_adjoin_genY W).1

/-- `y` is transcendental over `F`. -/
theorem transcendental_genY : Transcendental F (genY W) := by
  intro hy
  apply transcendental_genX W
  obtain ⟨p, hp, hps, -⟩ := exists_cubic_genX W
  have hint : IsIntegral F⟮genY W⟯ (genX W) := ⟨p, hp, hps⟩
  have : Algebra.IsAlgebraic F F⟮genY W⟯ :=
    IntermediateField.isAlgebraic_adjoin_simple hy.isIntegral
  exact hint.isAlgebraic.restrictScalars F

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom
