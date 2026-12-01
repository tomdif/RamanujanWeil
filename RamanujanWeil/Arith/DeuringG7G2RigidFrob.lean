import RamanujanWeil.Arith.DeuringG7Genus2Descent
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap

/-!
# A3-ord, G7 C-descent: Frobenius compatibility in fixed-generator descent

`docs/ARITH_DEURING_G7_G2RIGID.md` §3. Target: `Genus2FixedDescent K`
(`Arith/DeuringG7Genus2Descent.lean`).

`Genus2FixedDescent` asks, for `Ψ^♯`-fixed generators `x, y` with a relation over `K`, for a
genus-2 curve `C / K` and `β : X ≅ C_k̄` over `k̄` with `β ≫ (id × Spec frob) = Ψ ≫ β`. This
file proves the last equation from a **Frobenius-free** descent statement:

* **`Genus2FixedModel K`** (named): for generators `x, y` of `k̄(X)` with a relation over `K`,
  there are `C : Genus2Curve K`, `β : X ≅ C_k̄` over `k̄`, and `x₀, y₀ ∈ K(C)` generating
  `K(C)` over `K` with `g^♯ x₀ = x`, `g^♯ y₀ = y` for `g = β ≫ pr₁ : X → C` (dominant).
  Mathematically: `C` is the regular projective model of `K(x)[y]/(y² + h₀ y − f₀)` (Tag 0BY1),
  smooth as `K` is perfect, `k̄ ⊗_K K(C) = k̄(X)`, and `β` is Tag 0BY1 uniqueness over `k̄`.

Proved here:

* `fromSpecStalk_comp_eq`: `Spec k(X) → X → Y` is `Spec (f^♯)` followed by `Spec k(Y) → Y`.
* `functionFieldMap_algebraMap`: a dominant `g : X → C` over `Spec k̄ → Spec K` is `K`-linear on
  function fields.
* `comp_eq_of_fixed`: if `Ψ^♯` fixes `g^♯ x₀`, `g^♯ y₀`, then `Ψ ≫ g = g` (both lie over the
  same map to `Spec K`, agree at the generic point, `X` reduced, `C` separated).
* **`genus2FixedDescent_of_model`**: `Genus2FixedModel K → Genus2FixedDescent K`
  (`pullback.hom_ext`: on `pr₁` it is `Ψ ≫ g = g`, on `pr₂` it is `Ψ ≫ s = s ≫ F`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Stacks.Frobenius

universe u

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.Genus2Descent.Rigid

open RamanujanWeil.Arith.Deuring.Geom RamanujanWeil.Arith.Deuring.Geom.G7
  RamanujanWeil.Arith.Deuring.Geom.G7.PrincipalFin RamanujanWeil.Ihara
  RamanujanWeil.Arith.Deuring.Geom.G7.Genus2Descent

attribute [local instance] RamanujanWeil.Ihara.fact_ringChar_prime

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.overlappingInstances false

/-! ## Morphisms and function fields -/

section General

/-- `Spec k(X) → X → Y` factors through `Spec (f^♯) : Spec k(X) → Spec k(Y)`. -/
theorem fromSpecStalk_comp_eq {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    [IsDominant f] :
    X.fromSpecStalk (genericPoint X) ≫ f =
      Spec.map f.functionFieldMap ≫ Y.fromSpecStalk (genericPoint Y) := by
  rw [Scheme.Hom.functionFieldMap, Spec.map_comp, Category.assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

theorem appLE_top_top' {X Y : Scheme.{u}} (g : X ⟶ Y) (h) : g.appLE ⊤ ⊤ h = g.appTop :=
  g.appLE_eq_app (U := ⊤)

/-- On global sections: `g ≫ t = s ≫ Spec φ` gives `g^♯ (t^♯ c) = s^♯ (φ c)`. -/
theorem appLE_appTop_ΓSpecIso' {X Y : Scheme.{u}} {R R' : CommRingCat.{u}} (s : X ⟶ Spec R')
    (t : Y ⟶ Spec R) (g : X ⟶ Y) (φ : R ⟶ R') (hg : g ≫ t = s ≫ Spec.map φ) (c : R) :
    g.appLE ⊤ ⊤ le_top (t.appTop ((Scheme.ΓSpecIso R).inv c)) =
      s.appTop ((Scheme.ΓSpecIso R').inv (φ c)) := by
  have h1 := Scheme.ΓSpecIso_inv_naturality φ
  have h3 : (Scheme.ΓSpecIso R').inv (φ c) =
      (Spec.map φ).appTop ((Scheme.ΓSpecIso R).inv c) := by
    have := congrArg (fun g => g c) h1; simpa only [CommRingCat.comp_apply] using this
  have h2 := congrArg Scheme.Hom.appTop hg
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h2
  have h4 := congrArg (fun g => g ((Scheme.ΓSpecIso R).inv c)) h2
  simp only [CommRingCat.comp_apply] at h4
  rw [h3, ← h4]
  exact congrArg (fun g' : Γ(Y, ⊤) ⟶ Γ(X, ⊤) =>
    g'.hom (t.appTop.hom ((Scheme.ΓSpecIso R).inv.hom c))) (appLE_top_top' g le_top)

/-- **A dominant morphism over `Spec k̄ → Spec K` is `K`-linear on function fields.** -/
theorem functionFieldMap_algebraMap {K k : Type u} [Field K] [Field k] [Algebra K k]
    {X Y : Scheme.{u}} (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of K)) [IsCurve k s] [IsCurve K t]
    [IsIntegral X] [IsIntegral Y] (g : X ⟶ Y) [IsDominant g]
    (hg : g ≫ t = s ≫ Spec.map (CommRingCat.ofHom (algebraMap K k))) (c : K) :
    letI := functionFieldAlgebra k s
    letI := functionFieldAlgebra K t
    g.functionFieldMap (algebraMap K Y.functionField c) =
      algebraMap k X.functionField (algebraMap K k c) := by
  letI := functionFieldAlgebra k s
  letI := functionFieldAlgebra K t
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  letI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  show g.functionFieldMap.hom ((Y.germToFunctionField ⊤).hom
      (t.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom c))) =
    (X.germToFunctionField ⊤).hom
      (s.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom (algebraMap K k c)))
  rw [Scheme.Hom.functionFieldMap_germToFunctionField g (U := ⊤) (V := ⊤) le_top]
  congr 1
  exact appLE_appTop_ΓSpecIso' s t g _ hg c

end General

/-! ## The named Prop -/

variable (K : Type u) [Field K] [Fintype K]

theorem isIntegral_genus2Curve (C : Genus2Curve K) : IsIntegral C.Y :=
  haveI := C.isCurve
  IsCurve.toIsVariety.toIsIntegral (f := C.t)

/-- **Descent of a curve with generators over `K` (named; Frobenius-free).** If `x, y`
generate `k̄(X)` and satisfy `y² + h₀(x) y = f₀(x)` with `h₀, f₀ ∈ K[X]`, then `X ≅ C_k̄` over
`k̄` for a genus-2 curve `C / K`, and `x, y` come from generators `x₀, y₀` of `K(C)` along
`g = β ≫ pr₁ : X → C`.

Mathematically: `F₀ = K(x, y) ⊆ k̄(X)` is finitely generated of transcendence degree one, `C` is
its regular projective model (Tag 0BY1), smooth because `K` is perfect (Tag 0BY3).
`k̄ ⊗_K F₀ → k̄(X)` is an isomorphism (`{1, y}` is a basis over `K(x)` and over `k̄(x)`), so
`C_k̄` is integral with function field `k̄(X)`; `C_k̄` is smooth hence regular, and Tag 0BY1
uniqueness over `k̄` gives `β`, matching the generators. Genus and geometric irreducibility
transfer along `β` and flat base change. -/
def Genus2FixedModel : Prop :=
  ∀ (X : Scheme.{u}) (s : X ⟶ Spec (.of (AlgebraicClosure K)))
    [IsCurve (AlgebraicClosure K) s] [GeometricallyIrreducible s] [Smooth s] [IsProper s],
    genus s = 2 →
      letI := functionFieldAlgebra (AlgebraicClosure K) s
      haveI := isIntegral_of_isCurve s
      ∀ (x y : X.functionField) (h₀ f₀ : K[X]),
        Pres x y (h₀.map (algebraMap K (AlgebraicClosure K)))
          (f₀.map (algebraMap K (AlgebraicClosure K))) →
        E₂ K x y = ⊤ →
        ∃ C : Genus2Curve K, ∃ β : X ≅ fieldBaseChange (Over.mk C.t) (AlgebraicClosure K),
          β.hom ≫ pullback.snd C.t (specAlgebraMap K (AlgebraicClosure K)) = s ∧
          haveI := C.isCurve
          haveI := isIntegral_genus2Curve K C
          letI := functionFieldAlgebra K C.t
          ∃ (_ : IsDominant (β.hom ≫ pullback.fst C.t (specAlgebraMap K (AlgebraicClosure K))))
            (x₀ y₀ : C.Y.functionField),
            IntermediateField.adjoin K {x₀, y₀} = ⊤ ∧
            (β.hom ≫ pullback.fst C.t (specAlgebraMap K (AlgebraicClosure K))).functionFieldMap x₀
              = x ∧
            (β.hom ≫ pullback.fst C.t (specAlgebraMap K (AlgebraicClosure K))).functionFieldMap y₀
              = y

/-! ## Frobenius compatibility -/

variable {K}

theorem frobSpec_comp_specAlgebraMap :
    frobSpec K ≫ specAlgebraMap K (AlgebraicClosure K) = specAlgebraMap K (AlgebraicClosure K) := by
  rw [frobSpec_eq, specAlgebraMap, ← Spec.map_comp]
  congr 1
  ext c
  exact (Jac.JacSite.frob (k := K)).commutes c

/-- **`Ψ ≫ g = g`** when `Ψ^♯` fixes the images of generators of `K(C)`. -/
theorem comp_eq_of_fixed {X : Scheme.{u}} (s : X ⟶ Spec (.of (AlgebraicClosure K)))
    [IsCurve (AlgebraicClosure K) s] (Ψ : X ⟶ X) [IsIso Ψ] (hΨ : Ψ ≫ s = s ≫ frobSpec K)
    (C : Genus2Curve K) (g : X ⟶ C.Y)
    (hg : g ≫ C.t = s ≫ specAlgebraMap K (AlgebraicClosure K)) :
    haveI := isIntegral_of_isCurve s
    haveI := C.isCurve
    haveI := isIntegral_genus2Curve K C
    letI := functionFieldAlgebra K C.t
    ∀ [IsDominant g] (x₀ y₀ : C.Y.functionField), IntermediateField.adjoin K {x₀, y₀} = ⊤ →
      frobFF s Ψ (g.functionFieldMap x₀) = g.functionFieldMap x₀ →
      frobFF s Ψ (g.functionFieldMap y₀) = g.functionFieldMap y₀ → Ψ ≫ g = g := by
  haveI := isIntegral_of_isCurve s
  haveI := C.isCurve
  haveI := isIntegral_genus2Curve K C
  letI := functionFieldAlgebra K C.t
  letI := functionFieldAlgebra (AlgebraicClosure K) s
  intro _ x₀ y₀ hgen hx hy
  haveI := C.proper
  haveI := isDominant_fromSpecStalk_genericPoint X
  -- the ring maps agree
  have hring : g.functionFieldMap ≫ Ψ.functionFieldMap = g.functionFieldMap := by
    let ρ₁ : C.Y.functionField →+* X.functionField :=
      Ψ.functionFieldMap.hom.comp g.functionFieldMap.hom
    let ρ₂ : C.Y.functionField →+* X.functionField := g.functionFieldMap.hom
    have hle : (IntermediateField.adjoin K {x₀, y₀}).toSubfield ≤ RingHom.eqLocusField ρ₁ ρ₂ := by
      apply IntermediateField.adjoin_le_subfield
      · rintro _ ⟨c, rfl⟩
        show Ψ.functionFieldMap.hom (g.functionFieldMap.hom (algebraMap K _ c)) =
          g.functionFieldMap.hom (algebraMap K _ c)
        have hc := functionFieldMap_algebraMap s C.t g hg c
        simp only at hc
        rw [hc]
        have hτ := isFrobSemilinear_frobFF s Ψ hΨ (algebraMap K (AlgebraicClosure K) c)
        rw [← map_pow, FiniteField.pow_card] at hτ
        exact hτ
      · rintro w (rfl | rfl)
        · exact hx
        · exact hy
    ext z
    have hz : z ∈ (IntermediateField.adjoin K {x₀, y₀}).toSubfield := by
      show z ∈ IntermediateField.adjoin K {x₀, y₀}
      rw [hgen]; trivial
    exact hle hz
  refine ext_of_isDominant_of_isSeparated C.t ?_ (X.fromSpecStalk (genericPoint X)) ?_
  · rw [Category.assoc, hg, ← Category.assoc, hΨ, Category.assoc, frobSpec_comp_specAlgebraMap]
  · rw [← Category.assoc, fromSpecStalk_comp_eq Ψ, Category.assoc, fromSpecStalk_comp_eq g,
      ← Category.assoc, ← Spec.map_comp, hring]

/-- **Fixed-generator descent from the Frobenius-free model.** -/
theorem genus2FixedDescent_of_model (hM : Genus2FixedModel K) : Genus2FixedDescent K := by
  intro X s _ _ _ _ hg Ψ _ hΨ
  letI := functionFieldAlgebra (AlgebraicClosure K) s
  intro x y h₀ f₀ hP hE hx hy
  obtain ⟨C, β, hβs, hdom, x₀, y₀, hgen, hx₀, hy₀⟩ := hM X s hg x y h₀ f₀ hP hE
  refine ⟨C, β, hβs, ?_⟩
  have hgt : (β.hom ≫ pullback.fst C.t (specAlgebraMap K (AlgebraicClosure K))) ≫ C.t =
      s ≫ specAlgebraMap K (AlgebraicClosure K) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hβs]
  have hkey := comp_eq_of_fixed s Ψ hΨ C _ hgt x₀ y₀ hgen (by rw [hx₀]; exact hx)
    (by rw [hy₀]; exact hy)
  apply pullback.hom_ext
  · simp only [Category.assoc, galoisBaseChange_comp_fst]
    exact hkey.symm
  · simp only [Category.assoc, galoisBaseChange_comp_snd]
    change β.hom ≫ pullback.snd C.t (specAlgebraMap K (AlgebraicClosure K)) ≫ _ =
      Ψ ≫ β.hom ≫ pullback.snd C.t (specAlgebraMap K (AlgebraicClosure K))
    rw [← Category.assoc, hβs, hΨ, frobSpec_eq]

end RamanujanWeil.Arith.Deuring.Geom.G7.Genus2Descent.Rigid
