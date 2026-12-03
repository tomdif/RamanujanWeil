import RamanujanWeil.Arith.ChartBaseChange
import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassCubicCharts

/-!
# The affine chart of `E_W ×_K L` as `Spec L[W_L]`

For a Weierstrass curve `W` over a field `K` and a field extension `L / K`, the base change of
Stacks' chart `chartZ W : Spec K[W] ⟶ projOf W` along `Spec L ⟶ Spec K` is an open immersion

  `chartL W L : Spec L[W_L] ⟶ projOf W ×_{Spec K} Spec L`,

where the source is identified through `Spec (K[W] ⊗_K L) ≅ Spec K[W] ×_K Spec L`
(`pullbackSpecIso`) and `K[W] ⊗_K L ≃ L[W_L]` (`ChartBaseChange.coordinateRingTensorEquiv`).

With `L = k̄` the target is `Jac.Ew W` (`DeuringG1Jac`), so this is item 2 of `ChartDivisorClass`
(`docs/ARITH_DEURING_G7_CHARTDEDEKIND.md`).
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass
open scoped TensorProduct
open Polynomial

namespace RamanujanWeil.ChartBaseChange

variable {K : Type u} [Field K] (W : WeierstrassCurve K) (L : Type u) [Field L] [Algebra K L]

/-- `K[W] ⊗_K L ≃ L[W_L]`, the swap of `coordinateRingTensorEquiv`. -/
noncomputable def coordinateRingTensorEquiv' :
    W.toAffine.CoordinateRing ⊗[K] L ≃+* (W.baseChange L).toAffine.CoordinateRing :=
  (Algebra.TensorProduct.comm K W.toAffine.CoordinateRing L).toRingEquiv.trans
    (coordinateRingTensorEquiv (L := L) W.toAffine).toRingEquiv

/-- The base change of `chartZ W` to `L`, between the two fibre products over `Spec K`. -/
noncomputable def chartPullback :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap K W.toAffine.CoordinateRing)))
        (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⟶
      pullback (projectionOf W) (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  pullback.map _ _ _ _ (chartZ W) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, chartZ_projectionOf]) (by rw [Category.comp_id, Category.id_comp])

instance : IsOpenImmersion (chartPullback W L) := by
  unfold chartPullback
  infer_instance

/-- **The chart of `projOf W ×_K L` over `L`**: `Spec L[W_L] ⟶ projOf W ×_{Spec K} Spec L`. -/
noncomputable def chartL :
    Spec (.of (W.baseChange L).toAffine.CoordinateRing) ⟶
      pullback (projectionOf W) (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  Spec.map (coordinateRingTensorEquiv' W L).toCommRingCatIso.hom ≫
    (pullbackSpecIso K W.toAffine.CoordinateRing L).inv ≫ chartPullback W L

/-- **The chart over `L` is an open immersion.** -/
instance isOpenImmersion_chartL : IsOpenImmersion (chartL W L) := by
  unfold chartL
  infer_instance

/-- `e'(of x ⊗ 1) = of (x.map (algebraMap K L))`. -/
lemma coordinateRingTensorEquiv'_of (x : K[X]) :
    coordinateRingTensorEquiv' W L (AdjoinRoot.of _ x ⊗ₜ (1 : L)) =
      AdjoinRoot.of _ (x.map (algebraMap K L)) := by
  simp only [coordinateRingTensorEquiv', RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe,
    AlgEquiv.coe_ringEquiv, Algebra.TensorProduct.comm_tmul, coordinateRingTensorEquiv,
    AlgEquiv.trans_apply, AdjoinRoot.tensorAlgEquiv_of]
  rw [← polyTensor_includeRight (K := K) (L := L) x, AdjoinRoot.coe_mapAlgEquiv,
    AdjoinRoot.map_of]
  rfl

/-- `e'(root ⊗ 1) = root`. -/
lemma coordinateRingTensorEquiv'_root :
    coordinateRingTensorEquiv' W L (AdjoinRoot.root _ ⊗ₜ (1 : L)) = AdjoinRoot.root _ := by
  simp only [coordinateRingTensorEquiv', RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe,
    AlgEquiv.coe_ringEquiv, Algebra.TensorProduct.comm_tmul, coordinateRingTensorEquiv,
    AlgEquiv.trans_apply, AdjoinRoot.tensorAlgEquiv_root]
  rw [AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]

/-- `e'(1 ⊗ c) = algebraMap c`. -/
lemma coordinateRingTensorEquiv'_one_tmul (c : L) :
    coordinateRingTensorEquiv' W L ((1 : W.toAffine.CoordinateRing) ⊗ₜ c) =
      algebraMap L _ c := by
  simp only [coordinateRingTensorEquiv', RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe,
    AlgEquiv.coe_ringEquiv, Algebra.TensorProduct.comm_tmul]
  rw [← (coordinateRingTensorEquiv (L := L) W.toAffine).commutes c]
  congr 1

/-- `chartL ≫ fst` is the chart `chartZ` after `K[W] → K[W] ⊗ L ≃ L[W_L]`. -/
lemma chartL_fst :
    chartL W L ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom ((coordinateRingTensorEquiv' W L).toRingHom.comp
        Algebra.TensorProduct.includeLeftRingHom)) ≫ chartZ W := by
  simp only [chartL, chartPullback, Category.assoc, pullback.lift_fst]
  rw [pullbackSpecIso_inv_fst_assoc, ← Spec.map_comp_assoc]
  rfl

/-- `chartL ≫ snd` is the structure map of `Spec L[W_L]` over `Spec L`. -/
lemma chartL_snd :
    chartL W L ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap L (W.baseChange L).toAffine.CoordinateRing)) := by
  simp only [chartL, chartPullback, Category.assoc, pullback.lift_snd, Category.comp_id]
  rw [pullbackSpecIso_inv_snd, ← Spec.map_comp]
  congr 2
  ext c
  exact coordinateRingTensorEquiv'_one_tmul W L c

/-- The `L`-point of `L[W_L]` extending a `K`-algebra map `ψ : K[W] → L`. -/
noncomputable def extendHom (ψ : W.toAffine.CoordinateRing →ₐ[K] L) :
    (W.baseChange L).toAffine.CoordinateRing →+* L :=
  (Algebra.TensorProduct.productMap ψ ((Algebra.ofId L L).restrictScalars K)).toRingHom.comp
    (coordinateRingTensorEquiv' W L).symm.toRingHom

lemma extendHom_comp_includeLeft (ψ : W.toAffine.CoordinateRing →ₐ[K] L) :
    (extendHom W L ψ).comp ((coordinateRingTensorEquiv' W L).toRingHom.comp
      Algebra.TensorProduct.includeLeftRingHom) = ψ.toRingHom := by
  refine RingHom.ext fun a => ?_
  change (Algebra.TensorProduct.productMap ψ ((Algebra.ofId L L).restrictScalars K))
    ((coordinateRingTensorEquiv' W L).symm (coordinateRingTensorEquiv' W L (a ⊗ₜ 1))) = ψ a
  rw [RingEquiv.symm_apply_apply]
  simp

lemma extendHom_algebraMap (ψ : W.toAffine.CoordinateRing →ₐ[K] L) (c : L) :
    extendHom W L ψ (algebraMap L _ c) = c := by
  rw [← coordinateRingTensorEquiv'_one_tmul W L c]
  simp [extendHom]

/-- **A `K`-algebra map `K[W] → L` lifts through the chart over `L`.** -/
lemma specMap_extendHom_chartL (ψ : W.toAffine.CoordinateRing →ₐ[K] L) :
    Spec.map (CommRingCat.ofHom (extendHom W L ψ)) ≫ chartL W L =
      pullback.lift (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ chartZ W) (𝟙 _) (by
        rw [Category.assoc, chartZ_projectionOf, ← Spec.map_comp, Category.id_comp]
        congr 2
        ext r
        exact ψ.commutes r) := by
  apply pullback.hom_ext
  · rw [Category.assoc, chartL_fst, ← Spec.map_comp_assoc, pullback.lift_fst]
    congr 2
    rw [← CommRingCat.ofHom_comp, extendHom_comp_includeLeft]
  · rw [Category.assoc, chartL_snd, ← Spec.map_comp, pullback.lift_snd]
    rw [show (𝟙 (Spec (CommRingCat.of L))) = Spec.map (𝟙 _) from (Spec.map_id _).symm]
    congr 2
    ext c
    exact extendHom_algebraMap W L ψ c

end RamanujanWeil.ChartBaseChange
