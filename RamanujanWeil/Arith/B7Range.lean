import RamanujanWeil.Arith.B7S1d
import RamanujanWeil.Arith.B7K4b

/-!
# B7 — the invariant sections on `J × J'`

For the descent datum `descDatum`, the S1 invariance condition `φ_γ t = γ^* t` is `T_γ t = t`
(`φ_iff_Tγ`).
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory WeierstrassCurve WeierstrassCurve.Affine Opposite
open scoped CategoryTheory.MonObj

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass RamanujanWeil.B4 RamanujanWeil.B6
  Stacks.Zeta RamanujanWeil.Arith.Deuring.Geom.G7 RamanujanWeil.Arith.Deuring.Geom.G7.Fin.Weil
  Stacks.Tag01VSPullbackTensor RamanujanWeil.Arith.Deuring.Geom.G6
  RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois Stacks.Descent

open scoped Classical

attribute [local instance] constModObj

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K] [Fintype K] {W₀ W₁ : WeierstrassCurve K} [W₀.IsElliptic]
  [W₁.IsElliptic] {S : Jac.JacSite W₀} {S₁ : Jac.JacSite W₁} {ℓ : ℕ}
  (v : ∀ n : ℕ, Tor S.J (ℓ ^ (n + 1)) ≃+ Tor S₁.J (ℓ ^ (n + 1))) (n : ℕ)
  (h : DGeomGaps W₀ S ℓ) (h₁ : DGeomGaps W₁ S₁ ℓ)
  (L : CentralExt.GraphLevel ((thetaFamilyOf W₀ S h).H n) ((thetaFamilyOf W₁ S₁ h₁).H n) (v n))
  (hN : 2 ≤ ℓ ^ (n + 1)) (LD : LineWithDivisor S.J.hom (DJ W₀ S (ℓ ^ (n + 1))))
  (LD₁ : LineWithDivisor S₁.J.hom (DJ W₁ S₁ (ℓ ^ (n + 1))))
  [Finite (Γ ℓ v n)] (Q : TranslationQuotient (constJ (Γ ℓ v n)))

/-- **The S1 condition is `T_γ t = t`.** -/
theorem φ_iff_Tγ (g : Γ ℓ v n)
    (t : Γ(externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L, ⊤)) :
    Scheme.Modules.Hom.app ((descDatum v n h h₁ L hN LD LD₁ Q).φ g).hom ⊤ t =
        mpu (GaloisDescentData.twist (Γ ℓ v n) Q.q.left (action Q) g)
          (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L) t ↔
      Tγ v n h h₁ L hN LD LD₁ g t = t := by
  have hi : ∀ x, Scheme.Modules.Hom.app (prodG v n h h₁ L hN LD LD₁ g) ⊤
      (Scheme.Modules.Hom.app ((descDatum v n h h₁ L hN LD LD₁ Q).φ g).hom ⊤ x) = x := by
    intro x
    change Scheme.Modules.Hom.app (inv (prodG v n h h₁ L hN LD LD₁ g) ≫
      prodG v n h h₁ L hN LD LD₁ g) ⊤ x = x
    rw [IsIso.inv_hom_id]
    rfl
  have hi' : ∀ x, Scheme.Modules.Hom.app ((descDatum v n h h₁ L hN LD LD₁ Q).φ g).hom ⊤
      (Scheme.Modules.Hom.app (prodG v n h h₁ L hN LD LD₁ g) ⊤ x) = x := by
    intro x
    change Scheme.Modules.Hom.app (prodG v n h h₁ L hN LD LD₁ g ≫
      inv (prodG v n h h₁ L hN LD LD₁ g)) ⊤ x = x
    rw [IsIso.hom_inv_id]
    rfl
  constructor
  · intro e
    have := congrArg (Scheme.Modules.Hom.app (prodG v n h h₁ L hN LD LD₁ g) ⊤) e
    exact ((hi t).symm.trans this).symm
  · intro e
    have := congrArg (Scheme.Modules.Hom.app ((descDatum v n h h₁ L hN LD LD₁ Q).φ g).hom ⊤) e
    exact (this.symm.trans (hi' _))

omit [Finite (Γ ℓ v n)] in
/-- Linear algebra: an injective map onto the preimage of a subspace under an isomorphism. -/
lemma finrank_eq_of_range_iff {k V W U : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommMonoid U] [Module k U] (Ψ : V →ₗ[k] W)
    (hΨ : Function.Injective Ψ) (Φ : W ≃ₗ[k] U) (P : Submodule k U)
    (h : ∀ t, (∃ s, Ψ s = t) ↔ Φ t ∈ P) :
    Module.finrank k V = Module.finrank k P := by
  have hm : (LinearMap.range Ψ).map Φ.toLinearMap = P := by
    ext w
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨t, ⟨s, rfl⟩, rfl⟩
      exact (h _).1 ⟨s, rfl⟩
    · intro hw
      obtain ⟨s, hs⟩ := (h (Φ.symm w)).2 (by rwa [LinearEquiv.apply_symm_apply])
      exact ⟨Φ.symm w, ⟨s, hs⟩, LinearEquiv.apply_symm_apply _ _⟩
  rw [← LinearMap.finrank_range_of_inj hΨ, ← hm]
  exact (Φ.submoduleMap (LinearMap.range Ψ)).finrank_eq

omit [Finite (Γ ℓ v n)] in
lemma xOf_graph (x : Tor S.J (ℓ ^ (n + 1))) :
    xOf S S₁ v n ⟨grHom ℓ v n (Multiplicative.ofAdd x), ⟨_, rfl⟩⟩ = x := by
  apply Multiplicative.ofAdd.injective
  apply grHom_injective S S₁ v n
  exact grHom_xOf S S₁ v n _

set_option maxHeartbeats 2000000 in
theorem mp_inv [IsFinite Q.q.left] [Etale Q.q.left] [Surjective Q.q.left]
    (N : (SheafOfModules.isQuasicoherent Q.B.left.ringCatSheaf).FullSubcategory)
    (ε : (descF Q.q.left (action Q)).obj N ≅ descDatum v n h h₁ L hN LD LD₁ Q)
    (s : Γ(N.obj, ⊤)) (g : Multiplicative (Tor S.J (ℓ ^ (n + 1)))) :
    Tγ v n h h₁ L hN LD LD₁ (⟨grHom ℓ v n g, ⟨_, rfl⟩⟩ : Γ ℓ v n) (RamanujanWeil.B6.Ψ Q.q.left (action Q) N _ ε s) = (RamanujanWeil.B6.Ψ Q.q.left (action Q) N _ ε s) :=
  (φ_iff_Tγ v n h h₁ L hN LD LD₁ Q _ _).1 (Ψ_invariant Q.q.left (action Q) N _ ε s _)

set_option maxHeartbeats 2000000 in
open LevelDescent in
theorem mp_e [IsFinite Q.q.left] [Etale Q.q.left] [Surjective Q.q.left]
    (N : (SheafOfModules.isQuasicoherent Q.B.left.ringCatSheaf).FullSubcategory)
    (ε : (descF Q.q.left (action Q)).obj N ≅ descDatum v n h h₁ L hN LD LD₁ Q)
    (s : Γ(N.obj, ⊤)) (g : Multiplicative (Tor S.J (ℓ ^ (n + 1)))) :
    Φsec n hN LD LD₁ (Tγ v n h h₁ L hN LD LD₁ (⟨grHom ℓ v n g, ⟨_, rfl⟩⟩ : Γ ℓ v n) (RamanujanWeil.B6.Ψ Q.q.left (action Q) N _ ε s)) =
      thetaLevelRep (isScalarKernel_thetaFamilyOf h n) (isScalarKernel_thetaFamilyOf h₁ n) L
        (Multiplicative.ofAdd (xOf S S₁ v n (⟨grHom ℓ v n g, ⟨_, rfl⟩⟩ : Γ ℓ v n))) (Φsec n hN LD LD₁ (RamanujanWeil.B6.Ψ Q.q.left (action Q) N _ ε s)) :=
  Φsec_Tγ v n h h₁ L hN LD LD₁ _ _

omit [Finite (Γ ℓ v n)] in
theorem mp_x (g : Multiplicative (Tor S.J (ℓ ^ (n + 1)))) :
    Multiplicative.ofAdd (xOf S S₁ v n (⟨grHom ℓ v n g, ⟨_, rfl⟩⟩ : Γ ℓ v n)) = g :=
  congrArg Multiplicative.ofAdd (xOf_graph v n (Multiplicative.toAdd g))

set_option maxHeartbeats 2000000 in
open LevelDescent in
theorem range_famInv_mp [IsFinite Q.q.left] [Etale Q.q.left] [Surjective Q.q.left]
    (N : (SheafOfModules.isQuasicoherent Q.B.left.ringCatSheaf).FullSubcategory)
    (ε : (descF Q.q.left (action Q)).obj N ≅ descDatum v n h h₁ L hN LD LD₁ Q)
    (s : Γ(N.obj, ⊤)) (g : Multiplicative (Tor S.J (ℓ ^ (n + 1)))) :
    thetaLevelRep (isScalarKernel_thetaFamilyOf h n) (isScalarKernel_thetaFamilyOf h₁ n) L g
        (Φsec n hN LD LD₁ (RamanujanWeil.B6.Ψ Q.q.left (action Q) N _ ε s)) = Φsec n hN LD LD₁ (RamanujanWeil.B6.Ψ Q.q.left (action Q) N _ ε s) := by
  have e := mp_e v n h h₁ L hN LD LD₁ Q N ε s g
  rw [mp_inv v n h h₁ L hN LD LD₁ Q N ε s g, mp_x v n g] at e
  exact e.symm

set_option maxHeartbeats 2000000 in
open LevelDescent in
theorem range_famInv_mpr [IsFinite Q.q.left] [Etale Q.q.left] [Surjective Q.q.left]
    (N : (SheafOfModules.isQuasicoherent Q.B.left.ringCatSheaf).FullSubcategory)
    (ε : (descF Q.q.left (action Q)).obj N ≅ descDatum v n h h₁ L hN LD LD₁ Q)
    (t : Γ(externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L, ⊤))
    (hw : ∀ g, thetaLevelRep (isScalarKernel_thetaFamilyOf h n) (isScalarKernel_thetaFamilyOf h₁ n)
      L g (Φsec n hN LD LD₁ t) = Φsec n hN LD LD₁ t) :
    ∃ s, RamanujanWeil.B6.Ψ Q.q.left (action Q) N _ ε s = t :=
  Ψ_surjective Q.q.left (action Q) N _ ε t
    (fun g => (φ_iff_Tγ v n h h₁ L hN LD LD₁ Q g _).2 (by
      apply (Φsec n hN LD LD₁).injective
      rw [Φsec_Tγ]
      exact hw _))

set_option maxHeartbeats 4000000 in
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections LevelDescent in
/-- **`h⁰(B_n, N) = 1`.** -/
theorem finrank_descended (hℓ : ℓ.Prime) (hk : IsUnit (ℓ : AlgebraicClosure K))
    [IsFinite Q.q.left] [Etale Q.q.left] [Surjective Q.q.left]
    (N : (SheafOfModules.isQuasicoherent Q.B.left.ringCatSheaf).FullSubcategory)
    (ε : (descF Q.q.left (action Q)).obj N ≅ descDatum v n h h₁ L hN LD LD₁ Q) :
    letI := LevelDescent.overInst Q.B
    letI := globalSectionsModule (AlgebraicClosure K) Q.B.left N.obj
    Module.finrank (AlgebraicClosure K) Γ(N.obj, ⊤) = 1 := by
  letI := LevelDescent.overInst Q.B
  letI := globalSectionsModule (AlgebraicClosure K) Q.B.left N.obj
  have hπ : Q.q.left ≫ Q.B.hom = pullback.fst S.J.hom S₁.J.hom ≫ S.J.hom := Over.w Q.q
  letI := prodOver (S := S) (S₁ := S₁)
  letI := globalSectionsModule (AlgebraicClosure K) (pullback S.J.hom S₁.J.hom)
    (externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L)
  letI := globalSectionsModule (AlgebraicClosure K) (pullback S.J.hom S₁.J.hom)
    (descDatum v n h h₁ L hN LD LD₁ Q).module
  let Ψl' : Γ(N.obj, ⊤) →ₗ[AlgebraicClosure K]
      Γ(externalTensorProduct S.J.hom S₁.J.hom LD.L LD₁.L, ⊤) :=
    { toFun := RamanujanWeil.B6.Ψ Q.q.left (action Q) N _ ε
      map_add' := (ΨL Q.q.left (action Q) N _ ε (AlgebraicClosure K) _ Q.B.hom hπ).map_add
      map_smul' := (ΨL Q.q.left (action Q) N _ ε (AlgebraicClosure K) _ Q.B.hom hπ).map_smul }
  rw [finrank_eq_of_range_iff Ψl' (Ψ_injective Q.q.left (action Q) N _ ε) (Φsec n hN LD LD₁)
    (famInv h h₁ v n L) (fun t => ⟨fun ⟨s, hs⟩ => hs ▸ (Representation.mem_invariants _ _).2
      (range_famInv_mp v n h h₁ L hN LD LD₁ Q N ε s),
      fun hw => range_famInv_mpr v n h h₁ L hN LD LD₁ Q N ε t
        ((Representation.mem_invariants _ _).1 hw)⟩)]
  exact finrank_famInv_eq_one h h₁ v hℓ hk n L

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

