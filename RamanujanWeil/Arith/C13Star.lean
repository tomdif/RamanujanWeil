import RamanujanWeil.Arith.C12Unit
import RamanujanWeil.Arith.C9Transport
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.RefinementTransport

/-!
# C13 — (★): descent of a translate

For `τ_X ≫ f = f ≫ τ_Y` with `τ_X` commuting with the twists, and `Θ : τ_X^*E ≅ E'` intertwining
the descent maps, `descF(τ_Y^*N) ≅ E'` whenever `descF N ≅ E` (`descF_pull_iso`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Descent Opposite

universe v u

noncomputable section

namespace RamanujanWeil.C11

/-- The pure categorical core. -/
lemma pure_core {X : Scheme.{u}} (τ t : X ⟶ X) (hc : τ ≫ t = t ≫ τ) {M₀ M M' : X.Modules}
    (Dφ : M₀ ⟶ (Scheme.Modules.pullback t).obj M₀) (ε₀ : M₀ ⟶ M)
    (Eφ : M ≅ (Scheme.Modules.pullback t).obj M) (Θ : (Scheme.Modules.pullback τ).obj M ⟶ M')
    (E'φ : M' ≅ (Scheme.Modules.pullback t).obj M')
    (hε : Dφ ≫ (Scheme.Modules.pullback t).map ε₀ = ε₀ ≫ Eφ.hom)
    (hΘ : (Scheme.Modules.pullbackComp τ t).inv.app M ≫ (Scheme.Modules.pullback τ).map Eφ.inv ≫ Θ =
      (Scheme.Modules.pullbackCongr hc).hom.app M ≫ (Scheme.Modules.pullbackComp t τ).inv.app M ≫
        (Scheme.Modules.pullback t).map Θ ≫ E'φ.inv) :
    ((Scheme.Modules.pullback τ).map Dφ ≫ (Scheme.Modules.pullbackComp τ t).hom.app M₀ ≫
        (Scheme.Modules.pullbackCongr hc).hom.app M₀ ≫ (Scheme.Modules.pullbackComp t τ).inv.app M₀) ≫
      (Scheme.Modules.pullback t).map ((Scheme.Modules.pullback τ).map ε₀ ≫ Θ) =
    ((Scheme.Modules.pullback τ).map ε₀ ≫ Θ) ≫ E'φ.hom := by
  have nat : (Scheme.Modules.pullbackComp τ t).hom.app M₀ ≫
      (Scheme.Modules.pullbackCongr hc).hom.app M₀ ≫ (Scheme.Modules.pullbackComp t τ).inv.app M₀ ≫
        (Scheme.Modules.pullback t).map ((Scheme.Modules.pullback τ).map ε₀) =
      (Scheme.Modules.pullback τ).map ((Scheme.Modules.pullback t).map ε₀) ≫
        (Scheme.Modules.pullbackComp τ t).hom.app M ≫
        (Scheme.Modules.pullbackCongr hc).hom.app M ≫ (Scheme.Modules.pullbackComp t τ).inv.app M := by
    have n1 := (Scheme.Modules.pullbackComp τ t).hom.naturality ε₀
    have n2 := (Scheme.Modules.pullbackCongr hc).hom.naturality ε₀
    have n3 := (Scheme.Modules.pullbackComp t τ).inv.naturality ε₀
    simp only [Functor.comp_map] at n1 n2 n3
    rw [← n3, ← reassoc_of% n2, ← reassoc_of% n1]
  have hΘ' : (Scheme.Modules.pullbackComp τ t).hom.app M ≫
      (Scheme.Modules.pullbackCongr hc).hom.app M ≫ (Scheme.Modules.pullbackComp t τ).inv.app M ≫
        (Scheme.Modules.pullback t).map Θ =
      (Scheme.Modules.pullback τ).map Eφ.inv ≫ Θ ≫ E'φ.hom := by
    rw [← Category.assoc ((Scheme.Modules.pullback τ).map Eφ.inv), ← cancel_epi
      ((Scheme.Modules.pullbackComp τ t).inv.app M), Iso.inv_hom_id_app_assoc, ← Category.assoc,
      ← Category.assoc, hΘ]
    simp
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% nat, ← Functor.map_comp_assoc, hε, Functor.map_comp_assoc, hΘ']
  simp only [← Functor.map_comp_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

open RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois

variable {G : Type v} [Group G] [Finite G] {X Y : Scheme.{u}} (f : X ⟶ Y)
  (a : Gᵐᵒᵖ →* Aut (Over.mk f))

/-- The self-morphism of the one-element family covering `τ_Y`. -/
def selfHom (τX : X ⟶ X) (τY : Y ⟶ Y) (w : τX ≫ f = f ≫ τY) :
    (PreZeroHypercover.singleton f : PreZeroHypercover.{0} Y).HomOver
      (PreZeroHypercover.singleton f : PreZeroHypercover.{0} Y) τY where
  s₀ i := i
  h₀ _ := τX
  w₀ _ := w

set_option maxHeartbeats 1600000 in
/-- **(★) Descent of a translate.** -/
theorem descF_pull_iso (τX : X ⟶ X) (τY : Y ⟶ Y) (w : τX ≫ f = f ≫ τY)
    (hc : ∀ σ, τX ≫ GaloisDescentData.twist G f a σ = GaloisDescentData.twist G f a σ ≫ τX)
    (N : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory)
    (E E' : GaloisDescentData G f a) (ε : (descF f a).obj N ≅ E)
    (Θ : (Scheme.Modules.pullback τX).obj E.module ≅ E'.module)
    (hΘ : ∀ σ, (Scheme.Modules.pullbackComp τX (GaloisDescentData.twist G f a σ)).inv.app E.module ≫
        (Scheme.Modules.pullback τX).map (E.φ σ).inv ≫ Θ.hom =
      (Scheme.Modules.pullbackCongr (hc σ)).hom.app E.module ≫
        (Scheme.Modules.pullbackComp (GaloisDescentData.twist G f a σ) τX).inv.app E.module ≫
        (Scheme.Modules.pullback (GaloisDescentData.twist G f a σ)).map Θ.hom ≫ (E'.φ σ).inv) :
    Nonempty ((descF f a).obj ((Stacks.Modules.pullbackQcoh τY).obj N) ≅ E') := by
  let Φ := selfHom f τX τY w
  let D0 := (canonicalDescentFunctor (galoisFamily f)).obj N
  let P := (galoisDescentFunctor G f a).obj ((QuasicoherentDescentData.pullFunctor Φ).obj D0)
  have i1 : (descF f a).obj ((Stacks.Modules.pullbackQcoh τY).obj N) ≅ P :=
    (galoisDescentFunctor G f a).mapIso
      ((QuasicoherentDescentData.canonicalDescentFunctorCompPullFunctorIsoOver Φ).app N).symm
  let ε₀ : ((descF f a).obj N).module ≅ E.module :=
    ⟨ε.hom.hom, ε.inv.hom, congrArg GaloisDescentData.Hom.hom ε.hom_inv_id,
      congrArg GaloisDescentData.Hom.hom ε.inv_hom_id⟩
  let e : P.module ≅ E'.module := (Scheme.Modules.pullback τX).mapIso ε₀ ≪≫ Θ
  have hmain : ∀ σ, (P.φ σ).hom ≫ (Scheme.Modules.pullback (GaloisDescentData.twist G f a σ)).map e.hom =
      e.hom ≫ (E'.φ σ).hom := fun σ => by
    have k := galoisIso_pullD_hom' (a := a) τX τY w D0.obj σ (hc σ)
    refine (congrArg (· ≫ (Scheme.Modules.pullback (GaloisDescentData.twist G f a σ)).map e.hom)
      k).trans ?_
    exact pure_core τX _ (hc σ) _ ε₀.hom (E.φ σ) Θ.hom (E'.φ σ) (ε.hom.comm σ) (hΘ σ)
  refine ⟨i1 ≪≫ RamanujanWeil.C9.transportIso f a P E'.isQuasicoherent e ≪≫ eqToIso ?_⟩
  refine GaloisDescentData.Obj.ext rfl (heq_of_eq (funext fun σ => Iso.ext ?_))
  change e.inv ≫ (P.φ σ).hom ≫ (Scheme.Modules.pullback _).map e.hom = (E'.φ σ).hom
  rw [hmain σ, Iso.inv_hom_id_assoc]

end RamanujanWeil.C11
