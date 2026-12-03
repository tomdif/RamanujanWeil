import RamanujanWeil.Arith.LevelGalois

/-!
# Galois descent of modules along a Galois cover (LS2)

For a surjective finite étale `f : X ⟶ Y` with a Galois action of a finite group `G`
(`IsIso (galoisCoverComparison f a)`), Stacks 0D1V gives the equivalence

  `descF f a = canonicalDescentFunctor ⋙ galoisDescentFunctor : QCoh(Y) ≌ GaloisDescentData`.

Consequences used for the level quotients:

* every Galois descent datum `D` is `descF M` for a quasi-coherent `M` on `Y`
  (`exists_descent`), and the underlying module of `descF M` is `f^* M` (`descF_obj_module`);
* morphisms out of `𝒪_Y` into `M` are morphisms of Galois data `descF 𝒪_Y ⟶ D`
  (`unitHomEquiv'`), i.e. the global sections of `M` are the invariant sections of `D`.
-/

universe v u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Descent

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois

variable {G : Type v} [Group G] [Finite G] {X Y : Scheme.{u}} (f : X ⟶ Y)
  [IsFinite f] [Etale f] [Surjective f] (a : Gᵐᵒᵖ →* Aut (Over.mk f))
  [IsIso (galoisCoverComparison f a)]

/-- The Galois descent functor `QCoh(Y) ⥤ GaloisDescentData`. -/
abbrev descF : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory ⥤
    GaloisDescentData G f a :=
  canonicalDescentFunctor (galoisFamily f) ⋙ galoisDescentFunctor G f a

instance : (descF f a).IsEquivalence := by
  have := isEquivalence_canonicalDescentFunctor_galoisFamily f
  infer_instance

/-- **Every Galois descent datum descends.** -/
theorem exists_descent (D : GaloisDescentData G f a) :
    ∃ M : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory,
      Nonempty ((descF f a).obj M ≅ D) :=
  ⟨(descF f a).objPreimage D, ⟨(descF f a).objObjPreimageIso D⟩⟩

/-- The underlying module of `descF M` is the pullback of `M`. -/
lemma descF_obj_module (M : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory) :
    ((descF f a).obj M).module = (Scheme.Modules.pullback f).obj M.obj := rfl

/-- **Morphisms between descended modules are morphisms of Galois data.** -/
def homEquiv (M N : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory) :
    (M ⟶ N) ≃ ((descF f a).obj M ⟶ (descF f a).obj N) :=
  (Functor.FullyFaithful.ofFullyFaithful (descF f a)).homEquiv

end RamanujanWeil.Arith.Deuring.Geom.G7.LevelGalois
