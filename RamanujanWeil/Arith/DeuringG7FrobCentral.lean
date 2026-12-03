import RamanujanWeil.Arith.DeuringG7FrobCentralEpi
import RamanujanWeil.Arith.DeuringG7FrobCentralOrd

/-!
# A3-ord, G7 Θ + J: `FrobeniusCentral` (the quotient Frobenius `π_n` is central)

`docs/ARITH_DEURING_G7_FROBCENTRAL.md` §3. Discharges the named Prop `G7.ThetaJ.FrobeniusCentral K`
and, with `AbsFrobEpi` (`DeuringG7FrobCentralEpi`), reduces `ThetaJacobianModel K` to the three
remaining Θ/J inputs (`thetaJacobianModel_of_gaps3`).

**Why not naturality.** `π_n` is the *linearised* Frobenius: `π_n ≫ ψ_n = F_{B_n}` with `ψ_n`
semilinear over `F`. Every `K̄`-morphism commutes with the absolute Frobenius `F_{B_n}`
(`FX_nat`), but `α ≫ π_n = π_n ≫ α` is equivalent (given `F_{B_n}` epi) to `α ≫ ψ_n = ψ_n ≫ α`,
i.e. to `α` being defined over `𝔽_q`. That is false for supersingular curves
(`End_{K̄}(E)` is a maximal order in a quaternion algebra) and is exactly where ordinarity
(`p ∤ t`) enters. So this file uses `p ∤ t` essentially.

Route:

1. `π_W` is injective on `K̄`-points (`π ≫ Ψ = F` and `F` is bijective on points:
   `injective_of_isTwist`), and `Good π_W t q` (`good_frobeniusJacobian`).
2. `FrobCentral.comm_of_good` (dimension one, ordinary): every homomorphism among `J_W`, `J_{W'}`
   commutes with Frobenius.
3. For `α ∈ End(B_n)` put `c = α π_n − π_n α`. The four blocks `i^{(')} ≫ c ≫ p^{(')}` are
   commutators of homomorphisms among `J_W, J_{W'}`, hence `0`. So `i ≫ c` lands in
   `i(J_W) ∩ i'(J_{W'}) = i(J_W[ℓ^{n+1}])`; it is killed by `ℓ^{n+1}`, hence `0`
   (`Hom(J_W, B_n)` is torsion free). Likewise `i' ≫ c = 0`, so `q ≫ c = 0` and `c = 0`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

set_option linter.style.haveILetI false

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.FrobCentral

open RamanujanWeil.Arith.Deuring.Geom RamanujanWeil.Arith.Deuring.Geom.Jac
  RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Descent Stacks.Frobenius
  Stacks.Groupoids RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ RamanujanWeil.Arith.Deuring.PLink
  RamanujanWeil.Ihara RamanujanWeil.Arith.Deuring.Geom.G7.PrincipalFin

attribute [local instance] RamanujanWeil.Ihara.fact_ringChar_prime

variable {K : Type u} [Field K] [Fintype K]

/-! ### 1. A twisted Frobenius is injective on points -/

/-- If `π ≫ ψ = F_X` with `ψ` semilinear fixing the origin, then `π` is injective on points. -/
theorem injective_of_isTwist {X : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj X]
    {πX : X ⟶ X} {ψ : X.left ≅ X.left} (h : IsTwist πX ψ) (x : Pt X) (hx : x ≫ πX = 1) :
    x = 1 := by
  have h1 : Fq K ≫ x.left = Fq K ≫ (1 : Pt X).left := by
    have e1 : (x ≫ πX).left ≫ ψ.hom = Fq K ≫ x.left := by
      rw [Over.comp_left, Category.assoc, h.π_ψ, Fq_point]
    have e2 : (1 : Pt X).left = η[X].left := by
      rw [Hom.one_def, toUnit_unique (toUnit (𝟙_ _)) (𝟙 _), Category.id_comp]
    rw [← e1, hx, e2, h.one]
  have h2 : x.left = (1 : Pt X).left := (cancel_epi (Fq K)).1 h1
  exact Over.OverMorphism.ext h2

/-- The Frobenius of a Jacobian site is injective on points. -/
theorem jac_π_injective {W : WeierstrassCurve K} [W.IsElliptic] (S : JacSite W) (x : Pt S.J)
    (hx : x ≫ S.π = 1) : x = 1 :=
  injective_of_isTwist (isTwist_J S) x hx

/-! ### 2. `FrobeniusCentral` -/

variable (K) in
/-- **`FrobeniusCentral K`**: in the ordinary case `π_n` is central in `End(B_n)`. -/
theorem frobeniusCentral : FrobeniusCentral K := by
  intro W W' _ _ S S' ht hpt _ ℓ hℓ _ hk v hv n G α hα
  classical
  set p := ringChar K with hpdef
  haveI : CharP K p := ringChar.charP K
  haveI : CharP (AlgebraicClosure K) p :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
  obtain ⟨s, -, hcard⟩ := FiniteField.card K p
  have hq : Nat.card K = p ^ (s : ℕ) := by rw [Nat.card_eq_fintype_card, hcard]
  have hG : Good S.π (traceOfFrob W) (p ^ (s : ℕ)) := by
    have := good_frobeniusJacobian S.frobeniusJacobian
    rwa [hq] at this
  have hG' : Good S'.π (traceOfFrob W) (p ^ (s : ℕ)) := by
    have := good_frobeniusJacobian S'.frobeniusJacobian
    rwa [hq, ht] at this
  have hJ : abelianVarietyDimension S.J = 1 := S.frobeniusJacobian.dim_eq
  have hJ' : abelianVarietyDimension S'.J = 1 := S'.frobeniusJacobian.dim_eq
  -- step 2: homomorphisms among `J_W`, `J_{W'}` commute with Frobenius
  have c11 : ∀ f : S.J ⟶ S.J, IsMonHom f → f ≫ S.π = S.π ≫ f := fun f _ =>
    comm_of_good p hJ hJ (traceOfFrob W) s s.ne_zero hpt S.π S.π hG hG
      (jac_π_injective S) (jac_π_injective S) f
  have c12 : ∀ f : S.J ⟶ S'.J, IsMonHom f → f ≫ S'.π = S.π ≫ f := fun f _ =>
    comm_of_good p hJ hJ' (traceOfFrob W) s s.ne_zero hpt S.π S'.π hG hG'
      (jac_π_injective S) (jac_π_injective S') f
  have c21 : ∀ f : S'.J ⟶ S.J, IsMonHom f → f ≫ S.π = S'.π ≫ f := fun f _ =>
    comm_of_good p hJ' hJ (traceOfFrob W) s s.ne_zero hpt S'.π S.π hG' hG
      (jac_π_injective S') (jac_π_injective S) f
  have c22 : ∀ f : S'.J ⟶ S'.J, IsMonHom f → f ≫ S'.π = S'.π ≫ f := fun f _ =>
    comm_of_good p hJ' hJ' (traceOfFrob W) s s.ne_zero hpt S'.π S'.π hG' hG'
      (jac_π_injective S') (jac_π_injective S') f
  -- step 3
  set πB := G.πB S.π S'.π hv with hπB
  set c : G.B ⟶ G.B := (α ≫ πB) * (πB ≫ α)⁻¹ with hc
  haveI : IsMonHom c := by rw [hc]; infer_instance
  apply mul_inv_eq_one.mp
  change c = 1
  have hiπ : G.i ≫ πB = S.π ≫ G.i := G.i_πB hv
  have hi'π : G.i' ≫ πB = S'.π ≫ G.i' := G.i'_πB hv
  have hpπ : πB ≫ G.p = G.p ≫ S.π := (G.p_comm hv).symm
  have hp'π : πB ≫ G.p' = G.p' ≫ S'.π := (G.p'_comm hv).symm
  -- the four blocks vanish
  have b11 : G.i ≫ c ≫ G.p = 1 := by
    rw [hc, MonObj.mul_comp, GrpObj.inv_comp, MonObj.comp_mul, GrpObj.comp_inv]
    simp only [Category.assoc]
    rw [hpπ, ← Category.assoc G.i πB, hiπ]
    simp only [Category.assoc]
    have := c11 (G.i ≫ α ≫ G.p) inferInstance
    simp only [Category.assoc] at this
    rw [this, mul_inv_cancel]
  have b12 : G.i ≫ c ≫ G.p' = 1 := by
    rw [hc, MonObj.mul_comp, GrpObj.inv_comp, MonObj.comp_mul, GrpObj.comp_inv]
    simp only [Category.assoc]
    rw [hp'π, ← Category.assoc G.i πB, hiπ]
    simp only [Category.assoc]
    have := c12 (G.i ≫ α ≫ G.p') inferInstance
    simp only [Category.assoc] at this
    rw [this, mul_inv_cancel]
  have b21 : G.i' ≫ c ≫ G.p = 1 := by
    rw [hc, MonObj.mul_comp, GrpObj.inv_comp, MonObj.comp_mul, GrpObj.comp_inv]
    simp only [Category.assoc]
    rw [hpπ, ← Category.assoc G.i' πB, hi'π]
    simp only [Category.assoc]
    have := c21 (G.i' ≫ α ≫ G.p) inferInstance
    simp only [Category.assoc] at this
    rw [this, mul_inv_cancel]
  have b22 : G.i' ≫ c ≫ G.p' = 1 := by
    rw [hc, MonObj.mul_comp, GrpObj.inv_comp, MonObj.comp_mul, GrpObj.comp_inv]
    simp only [Category.assoc]
    rw [hp'π, ← Category.assoc G.i' πB, hi'π]
    simp only [Category.assoc]
    have := c22 (G.i' ≫ α ≫ G.p') inferInstance
    simp only [Category.assoc] at this
    rw [this, mul_inv_cancel]
  -- `i ≫ c` and `i' ≫ c` are torsion, hence trivial
  set N : ℤ := ((ℓ ^ (n + 1) : ℕ) : ℤ) with hN
  have hN0 : N ≠ 0 := by rw [hN]; exact_mod_cast (pow_ne_zero _ hℓ.ne_zero)
  have hpt_tor : ∀ w : Pt G.B, w ≫ G.p = 1 → w ≫ G.p' = 1 → w ^ N = 1 := by
    intro w hw hw'
    obtain ⟨x, hx⟩ := G.exists_eq_of_comp_p' hℓ w hw'
    obtain ⟨y, hy⟩ := G.exists_eq_of_comp_p hℓ w hw
    obtain ⟨x₀, hx₀⟩ := (G.mem_inter_iff w).1 ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    rw [hx₀, ← GrpObj.zpow_comp, hN, pt_zpow, MonObj.one_comp]
  have htriv : ∀ {E : Over (Spec (.of (AlgebraicClosure K)))} [GrpObj E]
      [AlgebraicGeometry.IsAbelianVariety (AlgebraicClosure K) E],
      abelianVarietyDimension E = 1 → ∀ g : E ⟶ G.B, IsMonHom g →
        g ≫ G.p = 1 → g ≫ G.p' = 1 → g = 1 := by
    intro E _ _ hE g _ hgp hgp'
    haveI : IsMonHom (g ^ N) := isMonHom_zpow_of_isCommMonObj _ _
    apply eq_one_of_zpow_eq_one hE g N hN0
    apply eq_one_of_infinite_pointKer hE
    have : pointKer (g ^ N) = Set.univ := by
      ext x
      simp only [pointKer, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      rw [GrpObj.comp_zpow]
      apply hpt_tor
      · rw [Category.assoc, hgp, MonObj.comp_one]
      · rw [Category.assoc, hgp', MonObj.comp_one]
    rw [this]
    haveI := infinite_points hE
    exact Set.infinite_univ
  have hic : G.i ≫ c = 1 := htriv hJ _ inferInstance (by rw [Category.assoc, b11])
    (by rw [Category.assoc, b12])
  have hi'c : G.i' ≫ c = 1 := htriv hJ' _ inferInstance (by rw [Category.assoc, b21])
    (by rw [Category.assoc, b22])
  -- `q ≫ c = 1`
  have hid : (𝟙 (S.J ⊗ S'.J) : S.J ⊗ S'.J ⟶ S.J ⊗ S'.J) =
      fst S.J S'.J ≫ ι₁ * snd S.J S'.J ≫ ι₂ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [MonObj.mul_comp, Category.assoc, Category.assoc, ι₁, ι₂, lift_fst, lift_fst,
        Category.comp_id, MonObj.comp_one, _root_.mul_one, Category.id_comp]
    · rw [MonObj.mul_comp, Category.assoc, Category.assoc, ι₁, ι₂, lift_snd, lift_snd,
        Category.comp_id, MonObj.comp_one, _root_.one_mul, Category.id_comp]
  have hqc : G.q ≫ c = G.q ≫ 1 := by
    rw [MonObj.comp_one, ← Category.id_comp G.q, hid, Category.assoc, MonObj.mul_comp]
    simp only [Category.assoc]
    rw [show ι₁ ≫ G.q ≫ c = G.i ≫ c by rw [Glue.i, Category.assoc],
      show ι₂ ≫ G.q ≫ c = G.i' ≫ c by rw [Glue.i', Category.assoc], hic, hi'c,
      MonObj.comp_one, MonObj.comp_one, _root_.mul_one]
  exact G.cancel c 1 hqc

/-! ### 3. Assembly -/

variable (K) in
/-- **`ThetaJacobianModel` from the three Θ/J inputs.** `FrobeniusCentral` and `AbsFrobEpi` are
now theorems. -/
theorem thetaJacobianModel_of_gaps3 (hΘ : ThetaDichotomy K) (hS : ThetaFrobStable K)
    (hJ : ThetaAlbanese K) : ThetaJacobianModel K :=
  thetaJacobianModel_of_gaps hΘ hS hJ (frobeniusCentral K) (absFrobEpi K)

end RamanujanWeil.Arith.Deuring.Geom.G7.FrobCentral

end
