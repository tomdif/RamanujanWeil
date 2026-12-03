import RamanujanWeil.Arith.TAlbR5_A7
import RamanujanWeil.Arith.DeuringDescentTwist
import RamanujanWeil.Arith.DeuringG7FrobCentralEpi
import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.JacobianFrobenius

/-!
# Leaf A12 (ThetaAlbanese): Frobenius compatibility `π_B ≫ φ_B = φ_B ≫ F_Ψ`

Setting: `K = 𝔽_q`, `K̄` its algebraic closure, `B` an abelian variety over `K̄` with a
homomorphism `π_B` and a twist `ψ` (`IsTwist π_B ψ`: `π_B ≫ ψ = ψ ≫ π_B = F_B`, `ψ` over `F`),
`X` a curve of the site with a twisted Frobenius `Ψ` (over `F`), `u : X ⟶ B` a curve map with
`Ψ ≫ u = (u · d) ≫ ψ` for a constant `d`, and `L₀` invertible with `ψ^*L₀ ≅ L₀` (leaf A2).

* `twistSq_comp_mul`: `ψ` is multiplicative, `(ψ ×_F ψ) ≫ μ = μ ≫ ψ` (cancel the epimorphism
  `π_B × π_B`, a factor of the absolute Frobenius of the integral scheme `B × B`).
* `schemePullbackClass_cubeBilin_twist`: if `g ≫ a = a' ≫ ψ` and `g ≫ b = b' ≫ ψ` then
  `g^* B_Q(a, b) = B_Q(a', b')` (termwise, using `ψ^*L₀ ≅ L₀`).
* `twisted_lam`: `Θ_T^* B_Q(u ∘ pr_X, x ∘ pr_T) = B_Q((u · d) ∘ pr_X, (x ≫ π_B) ∘ pr_T)`.
* **`πB_comp_phiB`** (leaf A12): `π_B ≫ φ_B = φ_B ≫ jacobianFrobenius … Ψ …`. The constant `d`
  is removed by leaf A8.
* `πB_comp_phiB_curveToB`: the same for A4's pointed map `u = incl · (incl σ)⁻¹`, from
  `Ψ ≫ incl = incl ≫ ψ`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj Opposite
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.TAlbR6

open Stacks.PicardFunctor Stacks.Frobenius RamanujanWeil.Arith.TAlb2 RamanujanWeil.Arith.TAlbR3
  RamanujanWeil.Arith.TAlbR4 RamanujanWeil.Arith.TAlbR5
  RamanujanWeil.Arith.Deuring.Geom RamanujanWeil.Arith.Deuring.Geom.G7
  RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ RamanujanWeil.Arith.Deuring.Descent
  RamanujanWeil.Arith.Deuring.Geom.G7.PrincipalFin RamanujanWeil.Ihara

attribute [local instance] RamanujanWeil.Ihara.fact_ringChar_prime

variable {K : Type u} [Field K] [Fintype K]


/-! ### `ψ` is multiplicative -/

section Twist

variable {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B] [IsAbelianVariety (AlgebraicClosure K) B]
  {πB : B ⟶ B} [IsMonHom πB] {ψ : B.left ≅ B.left}

/-- `ψ ×_F ψ` on `B ×_{K̄} B`. -/
abbrev twistSq (hψ : IsTwist πB ψ) : (B ⊗ B).left ⟶ (B ⊗ B).left :=
  pullback.map B.hom B.hom B.hom B.hom ψ.hom ψ.hom (Fq K) hψ.base.symm hψ.base.symm

theorem tensorHom_left_fst (a b : B ⟶ B) :
    (a ⊗ₘ b).left ≫ pullback.fst B.hom B.hom = pullback.fst B.hom B.hom ≫ a.left := by
  have h : (a ⊗ₘ b) ≫ fst B B = fst B B ≫ a := by simp
  have := congrArg CommaMorphism.left h
  simpa only [Over.comp_left, Over.fst_left] using this

theorem tensorHom_left_snd (a b : B ⟶ B) :
    (a ⊗ₘ b).left ≫ pullback.snd B.hom B.hom = pullback.snd B.hom B.hom ≫ b.left := by
  have h : (a ⊗ₘ b) ≫ snd B B = snd B B ≫ b := by simp
  have := congrArg CommaMorphism.left h
  simpa only [Over.comp_left, Over.snd_left] using this

theorem πsq_twistSq (hψ : IsTwist πB ψ) : (πB ⊗ₘ πB).left ≫ twistSq hψ = FX (B ⊗ B) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, reassoc_of% (tensorHom_left_fst πB πB), hψ.π_ψ]
    exact (FX_nat (X := B ⊗ B) (Y := B) (pullback.fst B.hom B.hom)).symm
  · rw [Category.assoc, pullback.lift_snd, reassoc_of% (tensorHom_left_snd πB πB), hψ.π_ψ]
    exact (FX_nat (X := B ⊗ B) (Y := B) (pullback.snd B.hom B.hom)).symm

theorem twistSq_πsq (hψ : IsTwist πB ψ) : twistSq hψ ≫ (πB ⊗ₘ πB).left = FX (B ⊗ B) := by
  apply pullback.hom_ext
  · rw [Category.assoc, tensorHom_left_fst, pullback.lift_fst_assoc, Category.assoc, hψ.ψ_π]
    exact (FX_nat (X := B ⊗ B) (Y := B) (pullback.fst B.hom B.hom)).symm
  · rw [Category.assoc, tensorHom_left_snd, pullback.lift_snd_assoc, Category.assoc, hψ.ψ_π]
    exact (FX_nat (X := B ⊗ B) (Y := B) (pullback.snd B.hom B.hom)).symm

theorem epi_πsq (hψ : IsTwist πB ψ) : Epi (πB ⊗ₘ πB).left := by
  haveI := isIntegral_tensor B
  haveI : Epi (FX (B ⊗ B)) := FrobCentral.epi_absoluteFrobeniusPow _ _ _ _
  rw [← twistSq_πsq hψ] at this
  exact epi_of_epi (twistSq hψ) (πB ⊗ₘ πB).left

/-- **`ψ` is multiplicative**: `(ψ ×_F ψ) ≫ μ = μ ≫ ψ`. -/
theorem twistSq_comp_mul (hψ : IsTwist πB ψ) :
    twistSq hψ ≫ μ[B].left = μ[B].left ≫ ψ.hom := by
  haveI := epi_πsq hψ
  rw [← cancel_epi (πB ⊗ₘ πB).left, ← Category.assoc, πsq_twistSq hψ,
    FX_nat (X := B ⊗ B) (Y := B) μ[B].left, ← hψ.π_ψ, ← Category.assoc, ← Category.assoc,
    ← Over.comp_left, ← Over.comp_left, IsMonHom.mul_hom]

theorem lift_left_fst {Z : Over (Spec (.of (AlgebraicClosure K)))} (a b : Z ⟶ B) :
    (lift a b).left ≫ pullback.fst B.hom B.hom = a.left := by
  have := congrArg CommaMorphism.left (lift_fst a b)
  simpa only [Over.comp_left, Over.fst_left] using this

theorem lift_left_snd {Z : Over (Spec (.of (AlgebraicClosure K)))} (a b : Z ⟶ B) :
    (lift a b).left ≫ pullback.snd B.hom B.hom = b.left := by
  have := congrArg CommaMorphism.left (lift_snd a b)
  simpa only [Over.comp_left, Over.snd_left] using this

/-- Products of `ψ`-intertwined maps are `ψ`-intertwined. -/
theorem mul_twist (hψ : IsTwist πB ψ) {Z : Over (Spec (.of (AlgebraicClosure K)))} (g : Z.left ⟶ Z.left)
    {a a' b b' : Z ⟶ B} (ha : g ≫ a.left = a'.left ≫ ψ.hom)
    (hb : g ≫ b.left = b'.left ≫ ψ.hom) :
    g ≫ (a * b).left = (a' * b').left ≫ ψ.hom := by
  have hl : g ≫ (lift a b).left = (lift a' b').left ≫ twistSq hψ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, lift_left_fst,
        reassoc_of% (lift_left_fst a' b'), ha]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, lift_left_snd,
        reassoc_of% (lift_left_snd a' b'), hb]
  rw [Hom.mul_def, Hom.mul_def, Over.comp_left, Over.comp_left, ← Category.assoc, hl,
    Category.assoc, twistSq_comp_mul hψ, Category.assoc]

end Twist

/-! ### Termwise invariance of `B_Q` -/

section Classes

variable {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B]
  (L₀ : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
  (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)
  {ψ : B.left ≅ B.left}

theorem pullbackPicardClass_comp_psi
    (hψL : Nonempty ((RingedSpaceModuleAdjunction.modulePullback
      ψ.hom.toLRSHom.toShHom).obj L₀ ≅ L₀))
    {Z : Scheme.{u}} (g : Z ⟶ B.left) :
    Stacks.SheafOfModules.pullbackPicardClass (g ≫ ψ.hom) L₀ hL =
      Stacks.SheafOfModules.pullbackPicardClass g L₀ hL := by
  obtain ⟨e⟩ := hψL
  have hinv : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf
      ((RingedSpaceModuleAdjunction.modulePullback ψ.hom.toLRSHom.toShHom).obj L₀) :=
    have := hL
    Stacks.RingedSpace.modulePullback_isInvertible _ L₀
  rw [Stacks.SheafOfModules.pullbackPicardClass_comp g ψ.hom L₀ hL hinv]
  exact Stacks.SheafOfModules.pullbackPicardClass_congr g _ _ hinv hL e

theorem schemePullbackClass_classQ_twist
    (hψL : Nonempty ((RingedSpaceModuleAdjunction.modulePullback
      ψ.hom.toLRSHom.toShHom).obj L₀ ≅ L₀))
    {Z : Over (Spec (.of (AlgebraicClosure K)))} (g : Z.left ⟶ Z.left) {a a' : Z ⟶ B}
    (ha : g ≫ a.left = a'.left ≫ ψ.hom) :
    Stacks.Picard.schemePullbackClass g (classQ B L₀ hL (Additive.ofMul a)) =
      classQ B L₀ hL (Additive.ofMul a') := by
  rw [classQ, schemePullbackClass_pullbackPicardClass]
  change Stacks.SheafOfModules.pullbackPicardClass (g ≫ a.left) L₀ hL =
    Stacks.SheafOfModules.pullbackPicardClass a'.left L₀ hL
  rw [ha, pullbackPicardClass_comp_psi L₀ hL hψL]

variable [IsCommMonObj B] [IsAbelianVariety (AlgebraicClosure K) B] {πB : B ⟶ B} [IsMonHom πB]

/-- **`g^* B_Q(a, b) = B_Q(a', b')`** when `g` intertwines `a, b` with `a', b'` via `ψ`. -/
theorem schemePullbackClass_cubeBilin_twist (hψ : IsTwist πB ψ)
    (hψL : Nonempty ((RingedSpaceModuleAdjunction.modulePullback
      ψ.hom.toLRSHom.toShHom).obj L₀ ≅ L₀))
    {Z : Over (Spec (.of (AlgebraicClosure K)))} (g : Z.left ⟶ Z.left) {a a' b b' : Z ⟶ B}
    (ha : g ≫ a.left = a'.left ≫ ψ.hom) (hb : g ≫ b.left = b'.left ≫ ψ.hom) :
    Stacks.Picard.schemePullbackClass g
        (Stacks.QuadraticMap.cubeBilin (classQ B L₀ hL) (Additive.ofMul a) (Additive.ofMul b)) =
      Stacks.QuadraticMap.cubeBilin (classQ B L₀ hL) (Additive.ofMul a') (Additive.ofMul b') := by
  simp only [Stacks.QuadraticMap.cubeBilin]
  rw [schemePullbackClass_sub, schemePullbackClass_sub,
    schemePullbackClass_classQ_twist L₀ hL hψL g ha,
    schemePullbackClass_classQ_twist L₀ hL hψL g hb]
  congr 2
  exact schemePullbackClass_classQ_twist L₀ hL hψL g (a := a * b) (a' := a' * b')
    (mul_twist hψ g ha hb)

end Classes


/-! ### Frobenius compatibility -/

theorem gen_fst {Z W Y : Scheme.{u}} {Θ : Z ⟶ Z} {p : Z ⟶ W} {Ψ : W ⟶ W} {u v : W ⟶ Y}
    {ψ : Y ⟶ Y} (h1 : Θ ≫ p = p ≫ Ψ) (hu : Ψ ≫ u = v ≫ ψ) : Θ ≫ (p ≫ u) = (p ≫ v) ≫ ψ := by
  rw [reassoc_of% h1, hu, Category.assoc]

theorem gen_snd {Z W Y : Scheme.{u}} {Θ : Z ⟶ Z} {p : Z ⟶ W} {FW : W ⟶ W} {x : W ⟶ Y}
    {FY π ψ : Y ⟶ Y} (h1 : Θ ≫ p = p ≫ FW) (hF : FW ≫ x = x ≫ FY) (hπ : π ≫ ψ = FY) :
    Θ ≫ (p ≫ x) = (p ≫ (x ≫ π)) ≫ ψ := by
  rw [reassoc_of% h1, hF, Category.assoc, Category.assoc, hπ]

section Frobenius

variable (S : BigFppfSite.{u}) {X : Scheme.{u}} (hX : S.Contains X)
  (hk : S.Contains (Spec (.of (AlgebraicClosure K)))) (f : S.obj hX ⟶ S.obj hk)
  [IsCurve (AlgebraicClosure K) (S.inclusion.map f)] [GeometricallyIrreducible (S.inclusion.map f)]
  [Smooth (S.inclusion.map f)] [IsProper (S.inclusion.map f)]
  [IsProjectiveVariety (AlgebraicClosure K) (S.inclusion.map f)]
  (σ : Spec (.of (AlgebraicClosure K)) ⟶ X) (hσ : σ ≫ S.inclusion.map f = 𝟙 _)
  (B : Over (Spec (.of (AlgebraicClosure K)))) [GrpObj B] [IsCommMonObj B] [IsAbelianVariety (AlgebraicClosure K) B]
  (L₀ : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
  (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)
  (uB : curveOver S hX hk f ⟶ B)
  {πB : B ⟶ B} [IsMonHom πB] {ψ : B.left ≅ B.left} (hψ : IsTwist πB ψ)
  (hψL : Nonempty ((RingedSpaceModuleAdjunction.modulePullback
      ψ.hom.toLRSHom.toShHom).obj L₀ ≅ L₀))
  (Ψ : X ⟶ X) (hΨ : Ψ ≫ S.inclusion.map f = S.inclusion.map f ≫ frobSpec K)
  (d : 𝟙_ (Over (Spec (.of (AlgebraicClosure K)))) ⟶ B)
  (hu : Ψ ≫ uB.left = (uB * (toUnit _ ≫ d)).left ≫ ψ.hom)

include hu in
theorem twisted_fst (T : BigFppfOver S (Spec (.of (AlgebraicClosure K))) hk) :
    twistedBaseChangeMap S hX hk f (ringChar K) (Jac.JacSite.specIsInChar (k := K)) (cardExp K)
        Ψ hΨ T ≫
        (fst (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj T) ≫ uB).left =
      (fst (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj T) ≫
        (uB * (toUnit _ ≫ d))).left ≫ ψ.hom := by
  have h1 := twistedBaseChangeMap_fst S hX hk f (ringChar K) (Jac.JacSite.specIsInChar (k := K))
    (cardExp K) Ψ hΨ T
  rw [Over.comp_left, Over.comp_left, Over.fst_left]
  exact gen_fst h1 hu

include hψ in
theorem twisted_snd (T : BigFppfOver S (Spec (.of (AlgebraicClosure K))) hk)
    (x : (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B) :
    twistedBaseChangeMap S hX hk f (ringChar K) (Jac.JacSite.specIsInChar (k := K)) (cardExp K)
        Ψ hΨ T ≫
        (snd (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj T) ≫ x).left =
      (snd (curveOver S hX hk f) ((Over.post (X := S.obj hk) S.inclusion).obj T) ≫
        (x ≫ πB)).left ≫ ψ.hom := by
  have h1 := twistedBaseChangeMap_snd S hX hk f (ringChar K) (Jac.JacSite.specIsInChar (k := K))
    (cardExp K) Ψ hΨ T
  have hF : absoluteFrobeniusPow _ (ringChar K)
      (isInCharacteristic_testScheme S hk (ringChar K) (Jac.JacSite.specIsInChar (k := K)) T)
      (cardExp K) ≫ x.left = x.left ≫ FX B :=
    absoluteFrobeniusPow_naturality _ _ _ _ _
  rw [Over.comp_left, Over.comp_left, Over.comp_left, Over.snd_left]
  exact gen_snd h1 hF hψ.π_ψ

include hψ hψL hu in
/-- **`Θ_T^* B_Q(u ∘ pr_X, x ∘ pr_T) = B_Q((u · d) ∘ pr_X, (x ≫ π_B) ∘ pr_T)`.** -/
theorem twisted_lam (T : BigFppfOver S (Spec (.of (AlgebraicClosure K))) hk)
    (x : (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B) :
    Stacks.Picard.schemePullbackClass
        (twistedBaseChangeMap S hX hk f (ringChar K) (Jac.JacSite.specIsInChar (k := K))
          (cardExp K) Ψ hΨ T) (lam S hX hk f B L₀ hL uB T x) =
      shiftedClass S hX hk f B L₀ hL d uB T (x ≫ πB) :=
  schemePullbackClass_cubeBilin_twist L₀ hL hψ hψL _
    (twisted_fst S hX hk f B uB Ψ hΨ d hu T) (twisted_snd S hX hk f B hψ Ψ hΨ T x)

variable [(picardFunctor S hX hk f).IsRepresentable]

include hψ hψL hu in
theorem classifyingMap_comp_jacobianFrobenius (T : BigFppfOver S (Spec (.of (AlgebraicClosure K))) hk)
    (x : (Over.post (X := S.obj hk) S.inclusion).obj T ⟶ B) :
    classifyingMap S hX hk f σ hσ T (lam S hX hk f B L₀ hL uB T x)
        (hasDegreeZero_lam S hX hk f σ hσ B L₀ hL uB T x) ≫
        jacobianFrobenius S hX hk f (ringChar K) (Jac.JacSite.specIsInChar (k := K))
          (cardExp K) Ψ hΨ σ hσ =
      classifyingMap S hX hk f σ hσ T (lam S hX hk f B L₀ hL uB T (x ≫ πB))
        (hasDegreeZero_lam S hX hk f σ hσ B L₀ hL uB T (x ≫ πB)) := by
  have hS : HasDegreeZero S hX hk f σ hσ T (shiftedClass S hX hk f B L₀ hL d uB T (x ≫ πB)) :=
    (hasDegreeZero_cubeBilin_const_iff S hX hk f σ hσ B L₀ hL d uB T (x ≫ πB)).2
      (hasDegreeZero_lam S hX hk f σ hσ B L₀ hL uB T (x ≫ πB))
  refine Eq.trans ?_ (classifyingMap_cubeBilin_const S hX hk f σ hσ B L₀ hL d uB T (x ≫ πB) hS
    (hasDegreeZero_lam S hX hk f σ hσ B L₀ hL uB T (x ≫ πB)))
  apply Additive.ofMul.injective
  apply (jacobianHomAddEquiv S hX hk f σ hσ T).injective
  apply Subtype.ext
  refine (jacobianHomAddEquiv_comp_jacobianFrobenius S hX hk f (ringChar K)
    (Jac.JacSite.specIsInChar (k := K)) (cardExp K) Ψ hΨ σ hσ T _).trans ?_
  rw [jacobianHomAddEquiv_classifyingMap, jacobianHomAddEquiv_classifyingMap]
  change (twistedPicardMap S hX hk f (ringChar K) (Jac.JacSite.specIsInChar (k := K)) (cardExp K)
      Ψ hΨ).app (op T) ((toPicardFunctor S hX hk f).app (op T) _) =
    (toPicardFunctor S hX hk f).app (op T) _
  rw [twistedPicardMap_toPicardFunctor, twisted_lam S hX hk f B L₀ hL uB hψ hψL Ψ hΨ d hu T x]

include hψ hψL hu in
/-- **Leaf A12 (Frobenius compatibility).** `π_B ≫ φ_B = φ_B ≫ F_Ψ`, for any curve map `u`
with `Ψ ≫ u = (u · d) ≫ ψ` for a constant `d`, and `ψ^*L₀ ≅ L₀`. -/
theorem πB_comp_phiB :
    πB ≫ phiB S hX hk f σ hσ B L₀ hL uB =
      phiB S hX hk f σ hσ B L₀ hL uB ≫
        jacobianFrobenius S hX hk f (ringChar K) (Jac.JacSite.specIsInChar (k := K))
          (cardExp K) Ψ hΨ σ hσ := by
  rw [← cancel_epi (siteOverIso S hk B).hom, ← Category.assoc, comp_phiB, ← Category.assoc,
    comp_phiB]
  exact (classifyingMap_comp_jacobianFrobenius S hX hk f σ hσ B L₀ hL uB hψ hψL Ψ hΨ d hu
    (siteOver S hk B) (siteOverIso S hk B).hom).symm

end Frobenius

/-! ### The pointed curve map of leaf A4 -/

section Theta

open RamanujanWeil.Arith.TAlbR2

variable (S : BigFppfSite.{u}) {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B]
  (T : ThetaCurveGeom B) (hX : S.Contains T.X)
  (hk : S.Contains (Spec (.of (AlgebraicClosure K)))) (f : S.obj hX ⟶ S.obj hk)
  (hf : S.inclusion.map f = T.incl ≫ B.hom)
  {πB : B ⟶ B} {ψ : B.left ≅ B.left} (hψ : IsTwist πB ψ) {Ψ : T.X ⟶ T.X}
  (h : Ψ ≫ T.incl = T.incl ≫ ψ.hom)

include hf hψ h in
/-- A constant map `X ⟶ B` with value `c` is `ψ`-intertwined with the constant `c ≫ π_B`. -/
theorem const_twist (c : 𝟙_ (Over (Spec (.of (AlgebraicClosure K)))) ⟶ B) :
    Ψ ≫ (toUnit (curveOver S hX hk f) ≫ c).left =
      (toUnit (curveOver S hX hk f) ≫ c ≫ πB).left ≫ ψ.hom := by
  have ht : (toUnit (curveOver S hX hk f)).left = S.inclusion.map f := by
    simpa using Over.w (toUnit (curveOver S hX hk f))
  have hc : Fq K ≫ c.left = c.left ≫ FX B := Fq_point (K := K) c
  rw [Over.comp_left, Over.comp_left, Over.comp_left, ht, Category.assoc, Category.assoc,
    hψ.π_ψ, ← hc, hf, ← Category.assoc, T.hΨ h hψ.base, Category.assoc]

variable [IsAbelianVariety (AlgebraicClosure K) B] [IsMonHom πB]

include hψ h in
/-- **A4's `u = incl · (incl σ)⁻¹` is `ψ`-intertwined up to a constant**:
`Ψ ≫ u = (u · d) ≫ ψ` with `d = c · (c⁻¹ ≫ π_B)`, `c = incl σ`. -/
theorem curveToB_twist :
    Ψ ≫ (curveToB T S hX hk f hf).left =
      (curveToB T S hX hk f hf *
        (toUnit _ ≫ (basePt T * ((basePt T)⁻¹ ≫ πB)))).left ≫ ψ.hom := by
  have hi : Ψ ≫ (inclOver T S hX hk f hf).left = (inclOver T S hX hk f hf).left ≫ ψ.hom := h
  have hm := mul_twist hψ (Z := curveOver S hX hk f) Ψ (a := inclOver T S hX hk f hf)
    (a' := inclOver T S hX hk f hf) (b := toUnit _ ≫ (basePt T)⁻¹)
    (b' := toUnit _ ≫ ((basePt T)⁻¹ ≫ πB)) hi (const_twist S T hX hk f hf hψ h (basePt T)⁻¹)
  have e1 : curveToB T S hX hk f hf =
      inclOver T S hX hk f hf * (toUnit _ ≫ (basePt T)⁻¹) := by
    rw [curveToB, pointedMap, GrpObj.comp_inv]
  have e2 : curveToB T S hX hk f hf * (toUnit _ ≫ (basePt T * ((basePt T)⁻¹ ≫ πB))) =
      inclOver T S hX hk f hf * (toUnit _ ≫ ((basePt T)⁻¹ ≫ πB)) := by
    rw [e1, MonObj.comp_mul, _root_.mul_assoc, ← _root_.mul_assoc (toUnit _ ≫ (basePt T)⁻¹),
      ← MonObj.comp_mul, _root_.inv_mul_cancel, MonObj.comp_one, _root_.one_mul]
  rw [e2, e1]
  exact hm

end Theta

section ThetaPhi

open RamanujanWeil.Arith.TAlbR2

variable (S : BigFppfSite.{u}) {B : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj B]
  [IsCommMonObj B] [IsAbelianVariety (AlgebraicClosure K) B]
  (T : ThetaCurveGeom B) (hX : S.Contains T.X)
  (hk : S.Contains (Spec (.of (AlgebraicClosure K)))) (f : S.obj hX ⟶ S.obj hk)
  (hf : S.inclusion.map f = T.incl ≫ B.hom)
  [IsCurve (AlgebraicClosure K) (S.inclusion.map f)]
  [GeometricallyIrreducible (S.inclusion.map f)]
  [Smooth (S.inclusion.map f)] [IsProper (S.inclusion.map f)]
  [IsProjectiveVariety (AlgebraicClosure K) (S.inclusion.map f)]
  [(picardFunctor S hX hk f).IsRepresentable]
  (L₀ : SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace))
  (hL : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf L₀)
  {πB : B ⟶ B} [IsMonHom πB] {ψ : B.left ≅ B.left} (hψ : IsTwist πB ψ)
  (hψL : Nonempty ((RingedSpaceModuleAdjunction.modulePullback
      ψ.hom.toLRSHom.toShHom).obj L₀ ≅ L₀))
  {Ψ : T.X ⟶ T.X} (h : Ψ ≫ T.incl = T.incl ≫ ψ.hom)

include hψ hψL h in
/-- **Leaf A12 for the theta curve** (A4's pointed map `u = incl · (incl σ)⁻¹`, A2's hypothesis
`ψ^*L₀ ≅ L₀`): `π_B ≫ φ_B = φ_B ≫ F_Ψ`. -/
theorem πB_comp_phiB_curveToB :
    πB ≫ phiB S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL (curveToB T S hX hk f hf) =
      phiB S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL (curveToB T S hX hk f hf) ≫
        jacobianFrobenius S hX hk f (ringChar K) (Jac.JacSite.specIsInChar (k := K))
          (cardExp K) Ψ (by rw [hf]; exact T.hΨ h hψ.base) T.σ (hσf T S hX hk f hf) :=
  πB_comp_phiB S hX hk f T.σ (hσf T S hX hk f hf) B L₀ hL (curveToB T S hX hk f hf) hψ hψL Ψ
    (by rw [hf]; exact T.hΨ h hψ.base) _ (curveToB_twist S T hX hk f hf hψ h)

end ThetaPhi

end RamanujanWeil.Arith.TAlbR6
