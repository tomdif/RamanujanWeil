import RamanujanWeil.Arith.TIface1_Level
import RamanujanWeil.Arith.TDichR2_P1
import RamanujanWeil.Arith.TDich4_P2
import RamanujanWeil.Arith.TDichR3_N2
import RamanujanWeil.Arith.DeuringG7LevelSect
import RamanujanWeil.Arith.DeuringG5Kernel
import RamanujanWeil.Arith.B7Ample
import RamanujanWeil.Arith.C7H0
import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.Product

/-!
# Leaf P3 (dichotomy): `L · L = 2` for the level polarization

For the level quotient `q : J × J' → B = (J × J')/Γ_n` (`N = ℓⁿ⁺¹`, `#Γ_n = N²`) and its level
polarization `P` (`TIface1_Level.LevelPolarization`, with `q^*P.L ≅ 𝒪(N·O) ⊠ 𝒪(N·O')`):

  `N² · (L · L) = (q^*L)² = (𝒪(N·O) ⊠ 𝒪(N·O'))² = 2 · N · N`,

by P2 (`TDich4.selfInt_pullback_abelian`, `q` finite locally free of rank `#Γ_n`), iso-invariance
of intersection numbers, and P1 (`TDichR2.selfInt_externalTensor`) with `deg 𝒪(N·O) = N`
(`PicBridge.curveDegree_LD`). Cancel `N² > 0`.

Auxiliary: `dim (J × J') = 2` (Stacks 0B2M) and `dim B = 2` (`q` and its cofactor
`s : B → J × J'`, `q ≫ s = [N]`, are both surjective).
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.TDichR4P3

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil
  RamanujanWeil.Arith.Deuring.Geom.G7.LevelIface Stacks.Groupoids

set_option linter.unusedSectionVars false

/-! ### Iso-invariance of a self-intersection -/

/-- `(M · M) = (T · T)` for `M ≅ T`. -/
theorem selfInt_congr_iso (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [IsProper p] (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞)) (M T : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 T] (e : M ≅ T) :
    intersectionNumber k p (𝟙 X) 2 hd ![M, M] = intersectionNumber k p (𝟙 X) 2 hd ![T, T] :=
  intersectionNumber_eq_of_forall_iso k p (𝟙 X) 2 hd _ _ (fun q => by
    fin_cases q
    · exact ⟨e⟩
    · exact ⟨e⟩)

variable {K : Type u} [Field K] [Fintype K] {W W' : WeierstrassCurve K} [W.IsElliptic]
  [W'.IsElliptic] {S : Jac.JacSite W} {S' : Jac.JacSite W'}

/-! ### Dimensions -/

theorem topologicalKrullDim_J (S : Jac.JacSite W) :
    topologicalKrullDim S.J.left = ((1 : ℕ) : WithBot ℕ∞) := by
  rw [topologicalKrullDim_eq_abelianVarietyDimension (A := S.J), S.dim_J]

/-- `dim (J × J') = 2`. -/
theorem topologicalKrullDim_prod (S : Jac.JacSite W) (S' : Jac.JacSite W') :
    topologicalKrullDim (S.J ⊗ S'.J).left = ((2 : ℕ) : WithBot ℕ∞) := by
  have h := topologicalKrullDim_pullback (AlgebraicClosure K) S.J.hom S'.J.hom
  change topologicalKrullDim (pullback S.J.hom S'.J.hom : Scheme.{u}) = _
  rw [h, topologicalKrullDim_J S, topologicalKrullDim_J S']
  rfl

theorem abDim_prod (S : Jac.JacSite W) (S' : Jac.JacSite W') :
    abelianVarietyDimension (S.J ⊗ S'.J) = 2 := by
  unfold abelianVarietyDimension
  rw [topologicalKrullDim_prod S S']
  rfl

/-- `dim B = 2` for a level quotient `B = (J × J')/Γ_n`. -/
theorem abDim_B {ℓ : ℕ} (hℓ : ℓ.Prime) {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))}
    {n : ℕ} (G : Glue (Γ ℓ v n)) : abelianVarietyDimension G.B = 2 := by
  have := isAbelianVariety_tensor S.J S'.J
  have hN : (((ℓ ^ (n + 1) : ℕ)) : ℤ) ≠ 0 := by
    exact_mod_cast pow_ne_zero _ hℓ.ne_zero
  have hΓ := zpow_mem_Γ (E := S.J) (E' := S'.J) ℓ v (n := n)
  have hs : Surjective (Deuring.G5.GlueS.sMap G _ hΓ).left := by
    have h : Surjective (G.q ≫ Deuring.G5.GlueS.sMap G _ hΓ).left := by
      rw [Deuring.G5.GlueS.q_sMap]
      exact surjective_zpow_id (AlgebraicClosure K) (S.J ⊗ S'.J) _ hN
    rw [Over.comp_left] at h
    exact Surjective.of_comp G.q.left _
  have := G.surj
  rw [← Deuring.Dual2.dim_eq_of_surjective G.q (Deuring.G5.GlueS.sMap G _ hΓ) G.surj hs,
    abDim_prod S S']

theorem topologicalKrullDim_B {ℓ : ℕ} (hℓ : ℓ.Prime)
    {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))} {n : ℕ} (G : Glue (Γ ℓ v n)) :
    topologicalKrullDim G.B.left = ((2 : ℕ) : WithBot ℕ∞) := by
  rw [topologicalKrullDim_eq_abelianVarietyDimension (A := G.B), abDim_B hℓ G]

/-! ### The polarization is invertible (Mathlib spelling) -/

theorem isInvertible_L {ℓ : ℕ}
    {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))}
    {hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)} {n : ℕ} {G : Glue (Γ ℓ v n)}
    (P : LevelPolarization S S' v hv n G) :
    SheafOfModules.IsInvertible G.B.left.presheaf G.B.left.ringCatSheaf.2 P.L :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp P.inv

/-- **Leaf P3: `L · L = 2`.** For the level quotient `B = (J × J')/Γ_n` (`ℓ` prime, invertible in
`k̄`) and its level polarization `P`, the self-intersection of `P.L` on the surface `B` is `2`. -/
theorem L_sq_eq_two {ℓ : ℕ} (hℓ : ℓ.Prime) (hk : IsUnit (ℓ : AlgebraicClosure K))
    {v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S'.J (ℓ ^ (n + 1))}
    {hv : ∀ n x, v n (torAct S.π _ x) = torAct S'.π _ (v n x)} {n : ℕ} {G : Glue (Γ ℓ v n)}
    (P : LevelPolarization S S' v hv n G) :
    letI := isInvertible_L P
    intersectionNumber (AlgebraicClosure K) G.B.hom (𝟙 _) 2 (topologicalKrullDim_B hℓ G).le
      ![P.L, P.L] = 2 := by
  let := isInvertible_L P
  have := isAbelianVariety_tensor S.J S'.J
  have hB := topologicalKrullDim_B hℓ G
  have hA := (topologicalKrullDim_prod S S').le
  have := G.rank
  have := G.surj
  have : SheafOfModules.IsInvertible (S.J ⊗ S'.J).left.presheaf
      (S.J ⊗ S'.J).left.ringCatSheaf.2 ((Scheme.Modules.pullback G.q.left).obj P.L) :=
    TDichR3N2.isInvertible_pullback' G.q.left P.L
  have h2 := TDich4.selfInt_pullback_abelian (AlgebraicClosure K) G.q (Nat.card (Γ ℓ v n))
    hB hA P.L
  have hT := TDichR2.isInvertible_externalTensorProduct S.J.hom S'.J.hom P.LD.L P.LD'.L
  have hiso := selfInt_congr_iso (AlgebraicClosure K) (S.J ⊗ S'.J).hom hA _ _ P.pullIso
  have : AlgebraicGeometry.IsIntegral S.J.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton S.J.hom
  have : AlgebraicGeometry.IsIntegral S'.J.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton S'.J.hom
  have := RamanujanWeil.C7.isIso_ΓSpecIso_inv_appTop (AlgebraicClosure K) S.J.hom
  have := RamanujanWeil.C7.isIso_ΓSpecIso_inv_appTop (AlgebraicClosure K) S'.J.hom
  have h1 := TDichR2.selfInt_externalTensor S.J.hom S'.J.hom
    (Stacks.Zeta.topologicalKrullDim_le_one S.J.hom)
    (Stacks.Zeta.topologicalKrullDim_le_one S'.J.hom) hA P.LD.L P.LD'.L
  rw [DGeom.PicBridge.curveDegree_LD, DGeom.PicBridge.curveDegree_LD] at h1
  have hcard : Nat.card (Γ ℓ v n) = (ℓ ^ (n + 1)) ^ 2 := by
    rw [LevelSect.natCard_Γ, natCard_tor ℓ hℓ hk n, Jac.JacSite.dim_J]
  rw [hiso, hcard] at h2
  have key : (((ℓ ^ (n + 1)) ^ 2 : ℕ) : ℤ) *
      intersectionNumber (AlgebraicClosure K) G.B.hom (𝟙 _) 2 hB.le ![P.L, P.L] =
      (((ℓ ^ (n + 1)) ^ 2 : ℕ) : ℤ) * 2 := by
    rw [← h2]
    refine h1.trans ?_
    push_cast
    ring
  have hpos : (((ℓ ^ (n + 1)) ^ 2 : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast pow_ne_zero _ (pow_ne_zero _ hℓ.ne_zero)
  exact mul_left_cancel₀ hpos key

end RamanujanWeil.Arith.Deuring.Geom.G7.TDichR4P3

