import StacksFrontier.AlgebraicGeometry.FibreProductAffineChart.BoxSectionsGlobalBijective
import StacksFrontier.AlgebraicGeometry.Properties.AmpleExternalTensorProduct
import StacksFrontier.AlgebraicGeometry.AmpleGlobalGeneration.Twist
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceGeneratingSections

/-!
# Bridge B5: underived Künneth for global sections of an external tensor product

Let `k` be a field, `f : X ⟶ Spec k` and `g : Y ⟶ Spec k` proper, and `L`, `N` quasi-coherent
(in particular invertible) modules on `X` and `Y`. The natural `k`-linear map

  `Γ(X, L) ⊗[k] Γ(Y, N) → Γ(X ×_k Y, pr₁^* L ⊗ pr₂^* N)`,  `s ⊗ t ↦ pr₁^* s ⊗ pr₂^* t`

is a linear equivalence (`kunnethSectionsEquiv`, `kunnethSectionsEquivOfInvertible`), with target
the Stacks external tensor `Stacks.AmpleExternalTensor.externalTensor f g L N`.

## Route

No derived bridge is used. The Stacks formalization already proves the underived statement for
`AlgebraicGeometry.externalTensorProduct` (Stacks Tags 0G45/0G46), by a Čech-type argument over
finite affine covers with affine overlaps:
`AlgebraicGeometry.bijective_globalBoxSectionMap_of_isProper`
(`FibreProductAffineChart/BoxSectionsGlobalBijective.lean`). The two spellings of the external
tensor product — `externalTensor` (via `RingedSpaceModuleAdjunction.modulePullback` and
`Stacks.RelativeVeryAmple.tensorModules`) and `externalTensorProduct` (via
`Scheme.Modules.pullback` and `sheafTensor`) — are *definitionally equal*
(`externalTensor_eq_externalTensorProduct`, proved by `rfl`). Invertible modules are
quasi-coherent by `Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule`.

## `k`-module structures

The primary statements use `AlgebraicGeometry.globalSectionsOverField k f F` (`Γ(X, F)` with
scalars restricted along `k ≅ Γ(Spec k) → Γ(X, ⊤)`; its degree-zero cohomology comparison is
`AlgebraicGeometry.cohomologyOverFieldZeroIso`). For consumers that use
`Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule` on schemes with
`X.Over (Spec k)` (as `DeuringG7LevelSect` does), `kunnethSectionsEquivOver` restates the
equivalence in that vocabulary, and `finrank_kunnethSections_over` gives
`h⁰(X ×_k Y, L ⊠ N) = h⁰(X, L) · h⁰(Y, N)`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open Stacks.Tag01VSPullbackTensor

universe u

noncomputable section

namespace RamanujanWeil.Arith.KunnethSections

variable (k : Type u) [Field k] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))

/-- **Spelling bridge.** The Stacks external tensor `pr₁^* L ⊗ pr₂^* N` of
`AmpleExternalTensorProduct` is definitionally `AlgebraicGeometry.externalTensorProduct`. -/
theorem externalTensor_eq_externalTensorProduct (L : X.Modules) (N : Y.Modules) :
    Stacks.AmpleExternalTensor.externalTensor f g L N = externalTensorProduct f g L N :=
  rfl

/-- **The Künneth comparison map on global sections**
`Γ(X, L) ⊗[k] Γ(Y, N) → Γ(X ×_k Y, pr₁^* L ⊗ pr₂^* N)`. -/
def kunnethSectionsMap (L : X.Modules) (N : Y.Modules) :
    (globalSectionsOverField k f L ⊗[k] globalSectionsOverField k g N) →ₗ[k]
      globalSectionsOverField k (pullback.fst f g ≫ f)
        (Stacks.AmpleExternalTensor.externalTensor f g L N) :=
  globalBoxSectionMap k f g L N

/-- The comparison map on a pure tensor is the external tensor section `s ⊠ t`. -/
theorem kunnethSectionsMap_tmul (L : X.Modules) (N : Y.Modules)
    (s : globalSectionsOverField k f L) (t : globalSectionsOverField k g N) :
    kunnethSectionsMap k f g L N (s ⊗ₜ[k] t) =
      externalTensorSection f g L N (U := ⊤) (V := ⊤) s t ⊤ (boxTopFst k f g)
        (boxTopSnd k f g) :=
  rfl

/-- **Explicit formula on pure tensors:** `s ⊗ t ↦ pr₁^* s ⊗ pr₂^* t`. Here
`modulesPullbackUnit p F ⊤ s` is the pullback section `p^* s` (the unit of `p^* ⊣ p_*` on
sections over `⊤`, landing over `p⁻¹ ⊤ = ⊤`, then restricted along the identity inclusion), and
`toTensorSheafSection` is the section of the sheaf tensor product attached to a pure tensor of
sections. -/
theorem kunnethSectionsMap_tmul_eq (L : X.Modules) (N : Y.Modules)
    (s : globalSectionsOverField k f L) (t : globalSectionsOverField k g N) :
    kunnethSectionsMap k f g L N (s ⊗ₜ[k] t) =
      Stacks.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection
        (pullback f g).toRingedSpace
        ((Scheme.Modules.pullback (pullback.fst f g)).obj L)
        ((Scheme.Modules.pullback (pullback.snd f g)).obj N) (Opposite.op ⊤)
        (((Scheme.Modules.pullback (pullback.fst f g)).obj L).presheaf.map
            (homOfLE (boxTopFst k f g)).op
            (modulesPullbackUnit (pullback.fst f g) L ⊤ s) ⊗ₜ
          ((Scheme.Modules.pullback (pullback.snd f g)).obj N).presheaf.map
            (homOfLE (boxTopSnd k f g)).op
            (modulesPullbackUnit (pullback.snd f g) N ⊤ t)) :=
  rfl

/-- **Underived Künneth in degree zero (B5), quasi-coherent form.** For `X`, `Y` proper over a
field `k` and `L`, `N` quasi-coherent, `s ⊗ t ↦ pr₁^* s ⊗ pr₂^* t` is a `k`-linear equivalence
`Γ(X, L) ⊗[k] Γ(Y, N) ≃ Γ(X ×_k Y, pr₁^* L ⊗ pr₂^* N)`. -/
def kunnethSectionsEquiv [IsProper f] [IsProper g] (L : X.Modules) (N : Y.Modules)
    [L.IsQuasicoherent] [N.IsQuasicoherent] :
    (globalSectionsOverField k f L ⊗[k] globalSectionsOverField k g N) ≃ₗ[k]
      globalSectionsOverField k (pullback.fst f g ≫ f)
        (Stacks.AmpleExternalTensor.externalTensor f g L N) :=
  LinearEquiv.ofBijective (kunnethSectionsMap k f g L N)
    (bijective_globalBoxSectionMap_of_isProper k f g L N)

@[simp] theorem kunnethSectionsEquiv_apply [IsProper f] [IsProper g] (L : X.Modules)
    (N : Y.Modules) [L.IsQuasicoherent] [N.IsQuasicoherent]
    (x : globalSectionsOverField k f L ⊗[k] globalSectionsOverField k g N) :
    kunnethSectionsEquiv k f g L N x = kunnethSectionsMap k f g L N x :=
  rfl

/-- **Underived Künneth in degree zero (B5), invertible form.** For `X`, `Y` proper over a field
`k` and `L`, `N` invertible, `Γ(X, L) ⊗[k] Γ(Y, N) ≃ₗ[k] Γ(X ×_k Y, pr₁^* L ⊗ pr₂^* N)`,
`s ⊗ t ↦ pr₁^* s ⊗ pr₂^* t` (`kunnethSectionsEquivOfInvertible_tmul`). -/
def kunnethSectionsEquivOfInvertible [IsProper f] [IsProper g] (L : X.Modules) (N : Y.Modules)
    [Stacks.Ample.IsInvertibleModule X L] [Stacks.Ample.IsInvertibleModule Y N] :
    (globalSectionsOverField k f L ⊗[k] globalSectionsOverField k g N) ≃ₗ[k]
      globalSectionsOverField k (pullback.fst f g ≫ f)
        (Stacks.AmpleExternalTensor.externalTensor f g L N) :=
  haveI := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  haveI := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule N
  kunnethSectionsEquiv k f g L N

/-- The invertible-form equivalence on a pure tensor is `pr₁^* s ⊗ pr₂^* t`. -/
theorem kunnethSectionsEquivOfInvertible_tmul [IsProper f] [IsProper g] (L : X.Modules)
    (N : Y.Modules) [Stacks.Ample.IsInvertibleModule X L] [Stacks.Ample.IsInvertibleModule Y N]
    (s : globalSectionsOverField k f L) (t : globalSectionsOverField k g N) :
    kunnethSectionsEquivOfInvertible k f g L N (s ⊗ₜ[k] t) =
      externalTensorSection f g L N (U := ⊤) (V := ⊤) s t ⊤ (boxTopFst k f g)
        (boxTopSnd k f g) :=
  rfl

/-- `h⁰(X ×_k Y, L ⊠ N) = h⁰(X, L) · h⁰(Y, N)`, in the `globalSectionsOverField` vocabulary. -/
theorem finrank_kunnethSections [IsProper f] [IsProper g] (L : X.Modules) (N : Y.Modules)
    [L.IsQuasicoherent] [N.IsQuasicoherent] :
    Module.finrank k (globalSectionsOverField k (pullback.fst f g ≫ f)
        (Stacks.AmpleExternalTensor.externalTensor f g L N)) =
      Module.finrank k (globalSectionsOverField k f L) *
        Module.finrank k (globalSectionsOverField k g N) := by
  rw [← (kunnethSectionsEquiv k f g L N).finrank_eq, Module.finrank_tensorProduct]

/-! ### The `globalSectionsModule` vocabulary -/

section Over

open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections

/-- `globalSectionsModule` on `Γ(F, ⊤)` and `globalSectionsOverField` define the same `k`-vector
space: the identity is `k`-linear. -/
def globalSectionsModuleEquiv (Z : Scheme.{u}) [Z.Over (Spec (.of k))] (F : Z.Modules) :
    letI := globalSectionsModule k Z F
    Γ(F, ⊤) ≃ₗ[k] globalSectionsOverField k (Z ↘ Spec (.of k)) F :=
  letI := globalSectionsModule k Z F
  { toFun := fun s => s
    invFun := fun s => s
    map_add' := fun _ _ => rfl
    map_smul' := fun c s => by
      have e : (Z ↘ Spec (.of k)).appLE ⊤ ⊤ (by simp) = (Z ↘ Spec (.of k)).appTop :=
        Scheme.Hom.appLE_eq_app _
      have h : baseRingHom k Z c =
          ((Scheme.ΓSpecIso (.of k)).inv ≫ (Z ↘ Spec (.of k)).appLE ⊤ ⊤ (by simp)).hom c := by
        rw [e]; rfl
      exact congrArg (fun r : Γ(Z, ⊤) => r • s) h
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

variable [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]

/-- The structure of `X ×_k Y` as a scheme over `k`, through the first projection. -/
abbrev pullbackOver :
    (pullback (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))).Over (Spec (.of k)) :=
  ⟨pullback.fst (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) ≫ X ↘ Spec (.of k)⟩

/-- **Underived Künneth in degree zero (B5), `globalSectionsModule` form.** For `X`, `Y` proper
schemes over a field `k` and `L`, `N` quasi-coherent,
`Γ(X, L) ⊗[k] Γ(Y, N) ≃ₗ[k] Γ(X ×_k Y, pr₁^* L ⊗ pr₂^* N)`, `s ⊗ t ↦ pr₁^* s ⊗ pr₂^* t`
(`kunnethSectionsEquivOver_tmul`), all `k`-structures being `globalSectionsModule`. -/
def kunnethSectionsEquivOver [IsProper (X ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    (L : X.Modules) (N : Y.Modules) [L.IsQuasicoherent] [N.IsQuasicoherent] :
    letI := globalSectionsModule k X L
    letI := globalSectionsModule k Y N
    letI := pullbackOver k (X := X) (Y := Y)
    letI := globalSectionsModule k _
      (Stacks.AmpleExternalTensor.externalTensor (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) L N)
    (Γ(L, ⊤) ⊗[k] Γ(N, ⊤)) ≃ₗ[k]
      Γ(Stacks.AmpleExternalTensor.externalTensor (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) L N,
        ⊤) :=
  letI := globalSectionsModule k X L
  letI := globalSectionsModule k Y N
  letI := pullbackOver k (X := X) (Y := Y)
  letI := globalSectionsModule k _
    (Stacks.AmpleExternalTensor.externalTensor (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) L N)
  TensorProduct.congr (globalSectionsModuleEquiv k X L) (globalSectionsModuleEquiv k Y N) ≪≫ₗ
    kunnethSectionsEquiv k (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) L N ≪≫ₗ
    (globalSectionsModuleEquiv k _ _).symm

/-- The `globalSectionsModule`-form equivalence on a pure tensor is `pr₁^* s ⊗ pr₂^* t`. -/
theorem kunnethSectionsEquivOver_tmul [IsProper (X ↘ Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] (L : X.Modules) (N : Y.Modules) [L.IsQuasicoherent]
    [N.IsQuasicoherent] (s : Γ(L, ⊤)) (t : Γ(N, ⊤)) :
    letI := globalSectionsModule k X L
    letI := globalSectionsModule k Y N
    letI := pullbackOver k (X := X) (Y := Y)
    letI := globalSectionsModule k _
      (Stacks.AmpleExternalTensor.externalTensor (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) L N)
    kunnethSectionsEquivOver k L N (s ⊗ₜ[k] t) =
      externalTensorSection (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) L N (U := ⊤) (V := ⊤) s t ⊤
        (boxTopFst k _ _) (boxTopSnd k _ _) :=
  rfl

/-- **`h⁰(X ×_k Y, L ⊠ N) = h⁰(X, L) · h⁰(Y, N)`** in the `globalSectionsModule` vocabulary, for
`X`, `Y` proper over `k` and `L`, `N` invertible. -/
theorem finrank_kunnethSections_over [IsProper (X ↘ Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] (L : X.Modules) (N : Y.Modules)
    [Stacks.Ample.IsInvertibleModule X L] [Stacks.Ample.IsInvertibleModule Y N] :
    letI := globalSectionsModule k X L
    letI := globalSectionsModule k Y N
    letI := pullbackOver k (X := X) (Y := Y)
    letI := globalSectionsModule k _
      (Stacks.AmpleExternalTensor.externalTensor (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) L N)
    Module.finrank k
        Γ(Stacks.AmpleExternalTensor.externalTensor (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) L N,
          ⊤) =
      Module.finrank k Γ(L, ⊤) * Module.finrank k Γ(N, ⊤) := by
  have := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  have := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule N
  let := globalSectionsModule k X L
  let := globalSectionsModule k Y N
  let := pullbackOver k (X := X) (Y := Y)
  let := globalSectionsModule k _
    (Stacks.AmpleExternalTensor.externalTensor (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) L N)
  rw [← (kunnethSectionsEquivOver k L N).finrank_eq, Module.finrank_tensorProduct]

end Over

end RamanujanWeil.Arith.KunnethSections

end

#print axioms RamanujanWeil.Arith.KunnethSections.kunnethSectionsEquivOfInvertible
#print axioms RamanujanWeil.Arith.KunnethSections.kunnethSectionsEquivOfInvertible_tmul
#print axioms RamanujanWeil.Arith.KunnethSections.finrank_kunnethSections_over
