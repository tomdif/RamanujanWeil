import RamanujanWeil.Arith.C3ZeroIso
import RamanujanWeil.Arith.B7S1a
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.FreeTower.Hyperplane
import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceGeneratingSections

/-!
# C3 — zero schemes under twisted pullbacks

For an invertible `L` with `h⁰(L) = 1`, isomorphisms `ψ, c` of the scheme and `ψ^*L ≅ c^*L`,
the zero scheme `Θ = Z(t)` of the unique section satisfies `ψ⁻¹Θ = c⁻¹Θ`
(`comap_zeroScheme_eq_of_iso`).
-/

universe u

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

namespace RamanujanWeil.C3

open Stacks.RegularSectionSequence

/-- The zero scheme (Stacks Tag 02OQ spelling). -/
abbrev ZS (X : Scheme.{u}) (M : X.Modules) (t : Γ(M, ⊤)) : X.IdealSheafData :=
  Stacks.RegularSectionSequence.zeroScheme X M t

lemma app_hom_inv {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (x : Γ(M, ⊤)) :
    Scheme.Modules.Hom.app e.inv ⊤ (Scheme.Modules.Hom.app e.hom ⊤ x) = x := by
  change Scheme.Modules.Hom.app (e.hom ≫ e.inv) ⊤ x = x
  rw [Iso.hom_inv_id]; rfl

/-- The comparison `f^* g^* M ≅ M` for `f ≫ g = 𝟙`. -/
def pullInvIso {X Y : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ X) (h : f ≫ g = 𝟙 X) (M : X.Modules) :
    (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ≅ M :=
  (Scheme.Modules.pullbackComp f g).app M ≪≫ (Scheme.Modules.pullbackCongr h).app M ≪≫
    (Scheme.Modules.pullbackId X).app M

lemma pullbackCongr_hom_pgs {Z T : Scheme.{u}} {u' v : Z ⟶ T} (h : u' = v) (F : T.Modules)
    (t : Γ(F, ⊤)) :
    Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr h).hom.app F) ⊤
      (pullbackGlobalSections u' F t) = pullbackGlobalSections v F t := by
  subst h
  rfl

/-- **`f^* g^* t = t`** through `pullInvIso`. -/
theorem pullInvIso_pgs {X Y : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ X) (h : f ≫ g = 𝟙 X)
    (M : X.Modules) (t : Γ(M, ⊤)) :
    Scheme.Modules.Hom.app (pullInvIso f g h M).hom ⊤
      (pullbackGlobalSections f _ (pullbackGlobalSections g M t)) = t := by
  change Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId X).hom.app M) ⊤
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr h).hom.app M) ⊤
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp f g).hom.app M) ⊤
        (pullbackGlobalSections f _ (pullbackGlobalSections g M t)))) = t
  rw [SectionsEqualizer.pullbackGlobalSections_comp, pullbackCongr_hom_pgs]
  exact Stacks.Chow.FreeTower.pullbackGlobalSections_id M t

/-- Pulling back global sections along a split epimorphism is injective. -/
theorem pgs_injective {X Y : Scheme.{u}} (g : Y ⟶ X) (f : X ⟶ Y) (h : f ≫ g = 𝟙 X)
    (M : X.Modules) : Function.Injective (pullbackGlobalSections g M) := by
  intro a b hab
  rw [← pullInvIso_pgs f g h M a, ← pullInvIso_pgs f g h M b, hab]

open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections in
/-- **`ψ⁻¹Θ = c⁻¹Θ`** for the zero scheme `Θ` of the nonzero section of an invertible `L` with
`h⁰(L) = 1`, whenever `ψ^*L ≅ c^*L` for isomorphisms `ψ, c`. -/
theorem comap_zeroScheme_eq_of_iso (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (L : X.Modules) [hL : Stacks.Ample.IsInvertibleModule X L]
    (hfin : letI := globalSectionsModule k X L; Module.finrank k Γ(L, ⊤) = 1)
    (ψ c : X ⟶ X) [IsIso ψ] [IsIso c]
    (e : (Scheme.Modules.pullback ψ).obj L ≅ (Scheme.Modules.pullback c).obj L)
    (t : Γ(L, ⊤)) (ht : t ≠ 0) :
    (ZS X L t).comap ψ = (ZS X L t).comap c := by
  letI := globalSectionsModule k X L
  haveI : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := hL
  haveI hcL : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback c).obj L) :=
    inferInstance
  haveI : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      ((Scheme.Modules.pullback c).obj L) := hcL
  set s' := Scheme.Modules.Hom.app e.hom ⊤ (pullbackGlobalSections ψ L t) with hs'
  have hA : ZS X _ s' = (ZS X L t).comap ψ :=
    (zeroScheme_iso e _).trans (Stacks.Divisors.zeroScheme_pullback ψ L t)
  have hic : inv c ≫ c = 𝟙 X := IsIso.inv_hom_id c
  set t₁ := Scheme.Modules.Hom.app (pullInvIso (inv c) c hic L).hom ⊤
    (pullbackGlobalSections (inv c) _ s') with ht₁
  have hB : ZS X L t₁ = (ZS X _ s').comap (inv c) :=
    (zeroScheme_iso (pullInvIso (inv c) c hic L) _).trans
      (Stacks.Divisors.zeroScheme_pullback (inv c) _ s')
  have ht₁0 : t₁ ≠ 0 := by
    intro h0
    have h1 : pullbackGlobalSections (inv c) _ s' = 0 := by
      have := congrArg (Scheme.Modules.Hom.app (pullInvIso (inv c) c hic L).inv ⊤) h0
      rw [map_zero] at this
      refine Eq.trans ?_ this
      exact (app_hom_inv _ _).symm
    have h2 : s' = 0 := pgs_injective (inv c) c (IsIso.hom_inv_id c) _
      (h1.trans (map_zero _).symm)
    have h3 : pullbackGlobalSections ψ L t = 0 := by
      have := congrArg (Scheme.Modules.Hom.app e.inv ⊤) h2
      rw [map_zero] at this
      refine Eq.trans ?_ this
      exact (app_hom_inv _ _).symm
    exact ht (pgs_injective ψ (inv ψ) (IsIso.inv_hom_id ψ) L (h3.trans (map_zero _).symm))
  obtain ⟨μ, hμ⟩ := (finrank_eq_one_iff_of_nonzero' t ht).1 hfin t₁
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact ht₁0 (by rw [← hμ, zero_smul])
  have hu : IsUnit (baseRingHom k X μ) := (IsUnit.mk0 μ hμ0).map _
  have hC : ZS X L t₁ = ZS X L t := by
    rw [← hμ]
    exact zeroScheme_smul hu.unit t
  calc (ZS X L t).comap ψ = ZS X _ s' := hA.symm
    _ = ((ZS X _ s').comap (inv c)).comap c := by
      rw [← Scheme.IdealSheafData.comap_comp, IsIso.hom_inv_id, Scheme.IdealSheafData.comap_id]
    _ = (ZS X L t).comap c := by rw [← hB, hC]

end RamanujanWeil.C3

