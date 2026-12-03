import RamanujanWeil.Arith.C9Compare

/-!
# C9 — the module of a pulled-back descent datum

For `τ_X ≫ f = f ≫ τ_Y`, `f^*(τ_Y^* M) ≅ τ_X^*(f^* M)` (`pullSquareIso`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Descent

universe v u

noncomputable section

namespace RamanujanWeil.C9

/-- `f^* τ_Y^* ≅ τ_X^* f^*` for a commutative square. -/
def pullSquareIso {X Y : Scheme.{u}} (f : X ⟶ Y) (τX : X ⟶ X) (τY : Y ⟶ Y)
    (h : τX ≫ f = f ≫ τY) (M : Y.Modules) :
    (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback τY).obj M) ≅
      (Scheme.Modules.pullback τX).obj ((Scheme.Modules.pullback f).obj M) :=
  (Scheme.Modules.pullbackComp f τY).app M ≪≫ (Scheme.Modules.pullbackCongr h.symm).app M ≪≫
    ((Scheme.Modules.pullbackComp τX f).app M).symm

variable {G : Type v} [Group G] [Finite G] {X Y : Scheme.{u}} (f : X ⟶ Y)
  (a : Gᵐᵒᵖ →* Aut (Over.mk f))

example (N : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory) :
    ((RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois.descF f a).obj N).module =
      (Scheme.Modules.pullback f).obj N.obj := rfl

end RamanujanWeil.C9
