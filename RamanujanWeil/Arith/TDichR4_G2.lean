import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AmpleSmoothIrreducible
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.CodimensionOne
import StacksFrontier.AlgebraicGeometry.Divisors.CanonicalSectionZeroScheme
import StacksFrontier.AlgebraicGeometry.RegularSectionSequence.Basic
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.ZPowFiniteLocallyFree
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVarietyEquivalentDefinitions
import StacksFrontier.Order.HeightCoheight

/-!
# Leaf G2 — integral curves on a smooth surface are effective Cartier divisors

Let `X` be smooth over a field `k` with `dim X = 2`, and `C ⊆ X` an integral closed subscheme
with `dim C = 1`. Then

* the irreducible closed set `C` has codimension one in `X` (`codimension_eq_one_of_dim`):
  its height in the poset of irreducible closed subsets is at least `dim C = 1`, so its
  coheight is at most `2 − 1`; and it is not all of `X`, since otherwise the closed immersion
  `C → X` would be a homeomorphism and `1 = 2`;
* the local rings of `X` are UFDs (smooth ⇒ regular ⇒ UFD), so `C` is an effective Cartier
  divisor ([Stacks, Tag 0AGA]) (`isEffectiveCartierDivisor_curve`);
* `C = Z(1_C)` for the canonical section of `𝒪_X(C)` (`curve_cartier`).

`curve_cartier_abelian` specializes to an abelian surface `B`.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

universe u

noncomputable section

namespace RamanujanWeil.Arith.TDichR4G2

open Stacks.Groupoids

/-- In any poset of irreducible closed sets: the height of `map ι ⊤` bounds the dimension of
the source of an inducing map. -/
theorem topologicalKrullDim_le_height_map {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {ι : Y → X} (hι : Topology.IsInducing ι) (Z : IrreducibleCloseds X)
    (hZ : ∀ s : IrreducibleCloseds Y, IrreducibleCloseds.map ι hι.continuous s ≤ Z) :
    topologicalKrullDim Y ≤ (height Z : WithBot ℕ∞) := by
  rw [height_eq_krullDim_Iic]
  exact krullDim_le_of_strictMono
    (fun s => (⟨IrreducibleCloseds.map ι hι.continuous s, hZ s⟩ : Set.Iic Z))
    (fun _ _ h => IrreducibleCloseds.map_strictMono_of_isInducing hι h)

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- **An integral closed subscheme of dimension one of an irreducible surface has codimension
one.** Its height among irreducible closed subsets is at least `dim C = 1` and
`height + coheight ≤ dim X = 2`; it is not all of `X`, since then `C → X` would be a
homeomorphism and `dim C = dim X`. -/
theorem codimension_eq_one_of_dim [IrreducibleSpace X]
    (hX : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (C : X.IdealSheafData) [IsIntegral C.subscheme]
    (hdim : topologicalKrullDim C.subscheme = ((1 : ℕ) : WithBot ℕ∞)) :
    codimension (IrreducibleCloseds.closureSingleton
      (C.subschemeι (_root_.genericPoint C.subscheme))) = 1 := by
  set ι := C.subschemeι
  set η := _root_.genericPoint C.subscheme
  set Y := IrreducibleCloseds.closureSingleton (ι η)
  have hemb : Topology.IsClosedEmbedding ι := ι.isClosedEmbedding
  have hη : closure ({η} : Set C.subscheme) = Set.univ := genericPoint_spec C.subscheme
  -- `Y` contains the image of everything
  have hrange : Set.range ι ⊆ (Y : Set X) := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ closure ({η} : Set C.subscheme) := hη ▸ Set.mem_univ x
    have := image_closure_subset_closure_image (f := ι) ι.continuous ⟨x, hx, rfl⟩
    simpa [Set.image_singleton, Y, IrreducibleCloseds.coe_closureSingleton] using this
  have hZ : ∀ s : IrreducibleCloseds C.subscheme,
      IrreducibleCloseds.map ι hemb.isInducing.continuous s ≤ Y := by
    intro s
    change closure (ι '' (s : Set C.subscheme)) ⊆ (Y : Set X)
    exact closure_minimal (fun _ ⟨x, _, hx⟩ => hrange ⟨x, hx⟩) Y.isClosed
  have hheight : ((1 : ℕ) : WithBot ℕ∞) ≤ (height Y : WithBot ℕ∞) := by
    have := topologicalKrullDim_le_height_map hemb.isInducing Y hZ
    rwa [hdim] at this
  have hsum := height_add_coheight_le_krullDim Y
  change _ ≤ topologicalKrullDim X at hsum
  rw [hX] at hsum
  have h1 : (1 : ℕ∞) ≤ height Y := by exact_mod_cast hheight
  have h2 : height Y + coheight Y ≤ ((2 : ℕ) : ℕ∞) := by
    have h2' : ((height Y + coheight Y : ℕ∞) : WithBot ℕ∞) ≤ (((2 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
      rw [WithBot.coe_add]
      exact hsum
    exact WithBot.coe_le_coe.mp h2'
  have hle : coheight Y ≤ 1 := by
    have : coheight Y + 1 ≤ 1 + 1 := by
      calc coheight Y + 1 ≤ coheight Y + height Y := add_le_add le_rfl h1
        _ = height Y + coheight Y := add_comm _ _
        _ ≤ ((2 : ℕ) : ℕ∞) := h2
        _ = 1 + 1 := by norm_num
    exact (ENat.add_le_add_iff_right (by simp)).mp this
  have hne : coheight Y ≠ 0 := by
    rw [coheight_ne_zero]
    intro hmax
    let T : IrreducibleCloseds X := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
    have hYT : Y = T := le_antisymm (fun _ _ => Set.mem_univ _) (hmax (fun _ _ => Set.mem_univ _))
    have hsurj : Function.Surjective ι := by
      intro y
      have hy : y ∈ (Y : Set X) := by rw [hYT]; exact Set.mem_univ y
      have hcl : closure ({ι η} : Set X) ⊆ Set.range ι :=
        closure_minimal (by simp) hemb.isClosed_range
      exact hcl hy
    have hhomeo : IsHomeomorph ι :=
      isHomeomorph_iff_isEmbedding_surjective.mpr ⟨hemb.toIsEmbedding, hsurj⟩
    have := IsHomeomorph.topologicalKrullDim_eq _ hhomeo
    rw [hdim, hX] at this
    exact absurd (by exact_mod_cast this : (1 : ℕ) = 2) (by norm_num)
  rw [codimension_eq_coheight]
  exact le_antisymm hle (Order.one_le_iff_ne_zero.mpr hne)

/-- **Leaf G2 (effective Cartier form).** An integral curve on an irreducible surface smooth over
a field is an effective Cartier divisor: the local rings are UFDs and `C` has codimension one
([Stacks, Tag 0AGA]). -/
theorem isEffectiveCartierDivisor_curve (f : X ⟶ Spec (.of k)) [Smooth f] [IrreducibleSpace X]
    (hX : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (C : X.IdealSheafData) [IsIntegral C.subscheme]
    (hdim : topologicalKrullDim C.subscheme = ((1 : ℕ) : WithBot ℕ∞)) :
    Stacks.Divisors.IsEffectiveCartierDivisor C := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  exact isEffectiveCartierDivisor_of_codimension_one_of_uniqueFactorizationMonoid C
    (codimension_eq_one_of_dim hX C hdim)
    (fun x _ => uniqueFactorizationMonoid_stalk_of_smooth f x)

/-- **Leaf G2.** An integral curve `C` on an irreducible surface `X` smooth over a field is the
zero scheme of a global section of an invertible sheaf: `M = 𝒪_X(C)`, `s = 1_C`. -/
theorem curve_cartier (f : X ⟶ Spec (.of k)) [Smooth f] [IrreducibleSpace X]
    (hX : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (C : X.IdealSheafData) [IsIntegral C.subscheme]
    (hdim : topologicalKrullDim C.subscheme = ((1 : ℕ) : WithBot ℕ∞)) :
    ∃ (M : X.Modules) (_ : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M)
      (s : Γ(M, ⊤)), Stacks.RegularSectionSequence.zeroScheme X M s = C := by
  have := isEffectiveCartierDivisor_curve f hX C hdim
  exact ⟨Stacks.Divisors.divisorSheaf C, inferInstance,
    Stacks.Divisors.divisorSheafGlobalSection C, Stacks.Divisors.zeroScheme_canonicalSection C⟩

/-- **Leaf G2 for an abelian surface.** -/
theorem curve_cartier_abelian (B : Over (Spec (.of k))) [GrpObj B] [AlgebraicGeometry.IsAbelianVariety k B]
    (h2 : abelianVarietyDimension B = 2)
    (C : B.left.IdealSheafData) [IsIntegral C.subscheme]
    (hdim : topologicalKrullDim C.subscheme = ((1 : ℕ) : WithBot ℕ∞)) :
    Stacks.Divisors.IsEffectiveCartierDivisor C ∧
    ∃ (M : B.left.Modules)
      (_ : SheafOfModules.IsInvertible B.left.sheaf.obj B.left.ringCatSheaf.property M)
      (s : Γ(M, ⊤)), Stacks.RegularSectionSequence.zeroScheme B.left M s = C := by
  have : Smooth B.hom := smooth_of_isAbelianVariety k B
  have : IrreducibleSpace B.left :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton B.hom
  have hX : topologicalKrullDim B.left = ((2 : ℕ) : WithBot ℕ∞) := by
    rw [topologicalKrullDim_eq_abelianVarietyDimension B, h2]
  exact ⟨isEffectiveCartierDivisor_curve B.hom hX C hdim, curve_cartier B.hom hX C hdim⟩

end RamanujanWeil.Arith.TDichR4G2
