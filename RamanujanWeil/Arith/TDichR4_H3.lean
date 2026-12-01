import RamanujanWeil.Arith.TDichR3_H2
import RamanujanWeil.Arith.DeuringG1Point
import RamanujanWeil.Arith.DeuringG7Tate

/-!
# Θ-dichotomy, leaf H3: genus-0 curves map constantly to the level quotient `B`

Setting of `ThetaDichotomyLvl`: `E = J_W`, `E' = J_{W'}` (elliptic curves over `K̄`),
`A = E × E'`, `Γ = Γ_n ⊆ A(K̄)` the graph of `v_n` (killed by `N = ℓⁿ⁺¹`), `G : Glue Γ` the
quotient `q : A → B`. The leaf's `g : B → E ⊗ E'` with `q ≫ g = [N]` is `lift G.p G.p'`
(`q ≫ p = N·pr₁`, `q ≫ p' = N·pr₂`, `DeuringG7Tate`); we use its two components directly.

* `exists_eq_const_of_closedPoints` (topology): a continuous map from an irreducible Jacobson
  space sending every closed point into a fixed finite set of closed points is constant.
* `const_to_J`: a morphism over `K̄` from a smooth proper genus-0 curve to `J_W` is constant
  (H2 applied after `aj⁻¹ : J_W ≅ E_W`, which has genus 1).
* **`P1_to_B_const` (leaf H3)**: a morphism over `K̄` from a smooth proper genus-0 curve `X` to
  `B` is constant. Proof: `φ ≫ p` and `φ ≫ p'` are constant, so for closed `x, x₀` the
  `K̄`-points `φ(x)`, `φ(x₀)` of `B` have the same images under `p, p'`; hence
  `φ(x) φ(x₀)⁻¹ ∈ i(E[N])` (`Glue.mem_inter_iff`), a finite set (`finite_tor`). Closed points of
  `X` are dense, so `φ(X)` lies in a finite set of closed points; `X` irreducible gives a point.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.H3

open RamanujanWeil.Arith.Deuring.Geom RamanujanWeil.Arith.Deuring.Geom.G7

/-! ### Topology -/

/-- A continuous map from an irreducible Jacobson space which sends every closed point into a
finite set of closed points is constant. -/
theorem exists_eq_const_of_closedPoints {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [IrreducibleSpace X] [JacobsonSpace X] (φ : X → Y) (hφ : Continuous φ) (F : Set Y)
    (hF : F.Finite) (hFc : ∀ y ∈ F, IsClosed ({y} : Set Y))
    (h : ∀ x : X, IsClosed ({x} : Set X) → φ x ∈ F) : ∃ y, ∀ x, φ x = y := by
  have hcl : ∀ G ⊆ F, IsClosed G := fun G hG => by
    rw [← Set.biUnion_of_singleton G]
    exact (hF.subset hG).isClosed_biUnion fun y hy => hFc y (hG hy)
  have hall : ∀ x, φ x ∈ F := by
    have hsub : closedPoints X ⊆ φ ⁻¹' F := fun x hx => h x hx
    have h2 := closure_minimal hsub ((hcl F le_rfl).preimage hφ)
    rw [closure_closedPoints] at h2
    exact fun x => h2 (Set.mem_univ x)
  obtain ⟨x₁⟩ := (inferInstance : Nonempty X)
  refine ⟨φ x₁, ?_⟩
  have hirr := (isPreirreducible_iff_isClosed_union_isClosed.1
    (IrreducibleSpace.isIrreducible_univ X).2)
    (φ ⁻¹' {φ x₁}) (φ ⁻¹' (F \ {φ x₁})) ((hFc _ (hall x₁)).preimage hφ)
    ((hcl _ Set.sdiff_subset).preimage hφ) (fun x _ => by
      by_cases hx : φ x = φ x₁
      · exact Or.inl hx
      · exact Or.inr ⟨hall x, hx⟩)
  rcases hirr with h1 | h1
  · exact fun x => h1 (Set.mem_univ x)
  · exact absurd rfl (h1 (Set.mem_univ x₁)).2

/-! ### `k`-points and closed points -/

section Points

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The image point of a `k`-point. -/
abbrev ptImg {Y : Over (Spec (.of k))} (p : Pt Y) : Y.left :=
  p.left (IsLocalRing.closedPoint k)

/-- `k`-points are determined by their image point. -/
theorem pt_ext {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] {p q : Pt Y}
    (h : ptImg p = ptImg q) : p = q := by
  ext1
  exact ext_of_apply_closedPoint_eq Y.hom (Over.w p) (Over.w q) h

/-- The image point of a `k`-point is closed. -/
theorem isClosed_ptImg {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] (p : Pt Y) :
    IsClosed ({ptImg p} : Set Y.left) :=
  ((pointEquivClosedPoint Y.hom) ⟨p.left, Over.w p⟩).2

variable {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX]
  {Y : Over (Spec (.of k))} (φ : X ⟶ Y.left) (hφ : φ ≫ Y.hom = sX)

/-- The `k`-point `φ(x)` of `Y` attached to a closed point `x` of `X`. -/
def ptOf (x : X) (hx : IsClosed ({x} : Set X)) : Pt Y :=
  Over.homMk (pointOfClosedPoint sX x hx ≫ φ) (by
    rw [Category.assoc, hφ, pointOfClosedPoint_comp]; rfl)

theorem ptImg_ptOf (x : X) (hx : IsClosed ({x} : Set X)) :
    ptImg (ptOf sX φ hφ x hx) = φ.base x := by
  show φ.base ((pointOfClosedPoint sX x hx).base (IsLocalRing.closedPoint k)) = φ.base x
  exact congrArg (fun z => φ.base z)
    (pointOfClosedPoint_apply sX x hx (IsLocalRing.closedPoint k))

/-- If `φ ≫ α` is constant, then the `k`-points `φ(x) ≫ α` agree. -/
theorem ptOf_comp_eq {Z : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom] (α : Y ⟶ Z)
    {c : Z.left} (hc : ∀ x, (φ ≫ α.left).base x = c) (x x' : X)
    (hx : IsClosed ({x} : Set X)) (hx' : IsClosed ({x'} : Set X)) :
    ptOf sX φ hφ x hx ≫ α = ptOf sX φ hφ x' hx' ≫ α := by
  apply pt_ext
  have e : ∀ (y : X) (hy : IsClosed ({y} : Set X)), ptImg (ptOf sX φ hφ y hy ≫ α) = c := by
    intro y hy
    have h1 := ptImg_ptOf sX φ hφ y hy
    have h2 := hc y
    rw [Scheme.Hom.comp_apply] at h2
    show α.left.base ((ptOf sX φ hφ y hy).left.base (IsLocalRing.closedPoint k)) = c
    exact (congrArg (fun z => α.left.base z) h1).trans h2
  rw [e, e]

end Points

/-! ### The concrete setting -/

section Concrete

open RamanujanWeil.Arith.Deuring.Geom.Jac

variable {K : Type u} [Field K] [Fintype K]

/-- A morphism over `K̄` from a smooth proper genus-0 curve to the Jacobian `J_W` of an elliptic
curve is constant: transport to `E_W` (genus one) by `aj⁻¹` and apply H2. -/
theorem const_to_J {W : WeierstrassCurve K} [W.IsElliptic] (S : JacSite W) {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of (AlgebraicClosure K))) [IsProper sX] [Smooth sX]
    [IsCurve (AlgebraicClosure K) sX] (hX : genus sX = 0) (ψ : X ⟶ S.J.left)
    (hψ : ψ ≫ S.J.hom = sX) : ∃ c, ∀ x, ψ.base x = c := by
  have hw : (ψ ≫ S.ajIso.inv.left) ≫ S.B.inclusion.map S.f = sX := by
    rw [Category.assoc]
    have := Over.w S.ajIso.inv
    erw [this]
    exact hψ
  obtain ⟨c, hc⟩ := RamanujanWeil.H2.const_of_genus0_genus1 sX (S.B.inclusion.map S.f) hX
    S.genus_f (ψ ≫ S.ajIso.inv.left) hw
  refine ⟨S.ajIso.hom.left.base c, fun x => ?_⟩
  have e : ψ = (ψ ≫ S.ajIso.inv.left) ≫ S.ajIso.hom.left := by
    rw [Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.comp_id]
  rw [e, Scheme.Hom.comp_apply, hc]

variable {W W' : WeierstrassCurve K} [W.IsElliptic] [W'.IsElliptic] {S : JacSite W}
  {S' : JacSite W'} {ℓ : ℕ} {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))}
  {n : ℕ}

/-- **Leaf H3.** Let `B = (J_W × J_{W'}) / Γ_n` be a level quotient (`G : Glue (Γ ℓ v n)`,
`ℓ` prime and invertible in `K̄`). Every morphism over `K̄` from a smooth proper curve of
genus `0` to `B` is constant. -/
theorem P1_to_B_const (G : Glue (Γ ℓ v n)) (hℓ : ℓ.Prime) (hℓk : IsUnit (ℓ : AlgebraicClosure K))
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of (AlgebraicClosure K))) [IsProper sX] [Smooth sX]
    [IsCurve (AlgebraicClosure K) sX] (hX : genus sX = 0) (φ : X ⟶ G.B.left)
    (hφ : φ ≫ G.B.hom = sX) : ∃ b, ∀ x, φ.base x = b := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace sX
  obtain ⟨c, hc⟩ := const_to_J S sX hX (φ ≫ G.p.left)
    (by rw [Category.assoc, Over.w G.p, hφ])
  obtain ⟨c', hc'⟩ := const_to_J S' sX hX (φ ≫ G.p'.left)
    (by rw [Category.assoc, Over.w G.p', hφ])
  have hfin : Finite (Tor S.J (ℓ ^ (n + 1))) := finite_tor (E := S.J) ℓ hℓ hℓk n
  by_cases h0 : ∃ x₀ : X, IsClosed ({x₀} : Set X)
  · obtain ⟨x₀, hx₀⟩ := h0
    let P₀ : Pt G.B := ptOf sX φ hφ x₀ hx₀
    refine exists_eq_const_of_closedPoints φ.base φ.continuous
      (Set.range fun t : Tor S.J (ℓ ^ (n + 1)) => ptImg ((pt t ≫ G.i) * P₀))
      (Set.finite_range _) (fun y ⟨t, ht⟩ => ht ▸ isClosed_ptImg _) (fun x hx => ?_)
    set w : Pt G.B := ptOf sX φ hφ x hx * P₀⁻¹ with hwdef
    have hw : w ≫ G.p = 1 := by
      rw [hwdef, MonObj.mul_comp, GrpObj.inv_comp,
        ptOf_comp_eq sX φ hφ G.p hc x x₀ hx hx₀, mul_inv_cancel]
    have hw' : w ≫ G.p' = 1 := by
      rw [hwdef, MonObj.mul_comp, GrpObj.inv_comp,
        ptOf_comp_eq sX φ hφ G.p' hc' x x₀ hx hx₀, mul_inv_cancel]
    obtain ⟨t, ht⟩ := (G.mem_inter_iff w).1
      ⟨G.exists_eq_of_comp_p' hℓ w hw', G.exists_eq_of_comp_p hℓ w hw⟩
    refine ⟨t, ?_⟩
    simp only
    rw [← ht, hwdef, inv_mul_cancel_right, ptImg_ptOf]
  · exact exists_eq_const_of_closedPoints φ.base φ.continuous ∅ Set.finite_empty
      (fun _ hy => absurd hy (Set.notMem_empty _)) (fun x hx => absurd ⟨x, hx⟩ h0)

end Concrete

end RamanujanWeil.Arith.Deuring.Geom.G7.H3
