import RamanujanWeil.Arith.DeuringG7DGeomFamily
import StacksFrontier.AlgebraicGeometry.Modules.SectionsTransportAlongIso
import StacksFrontier.AlgebraicGeometry.AmpleBridge.BaseChange
import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic

/-!
# B7 — principal polarization is invariant under isomorphism over `k`

Pulling the polarization back along `e⁻¹` keeps it invertible and ample, and
`globalSectionsOverPullbackIso` identifies the `k`-linear global sections.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

/-- **Principal polarization transports along isomorphisms over `k`.** -/
theorem principallyPolarized_of_iso {k : Type u} [Field k] {B B' : Over (Spec (.of k))}
    (e : B ≅ B') (hB : PrincipallyPolarized k B) : PrincipallyPolarized k B' := by
  letI : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
  letI : B'.left.Over (Spec (.of k)) := ⟨B'.hom⟩
  obtain ⟨L, hL, hamp, hfin⟩ := hB
  have hw : e.inv.left ≫ B.hom = B'.hom := Over.w e.inv
  haveI : IsIso e.inv.left := (inferInstance : IsIso ((Over.forget _).map e.inv))
  let d : B'.left ≅ B.left := asIso e.inv.left
  refine ⟨(Scheme.Modules.pullback e.inv.left).obj L,
    Stacks.InvertiblePullback.isInvertibleModule_pullback e.inv.left L,
    Stacks.AmpleBridge.isAmple_pullbackModule_of_isIso e.inv.left L hamp, ?_⟩
  have iso := globalSectionsOverPullbackIso d B.hom B'.hom hw (F := L) (Iso.refl ((Scheme.Modules.pullback e.inv.left).obj L))
  letI := Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule k
    B.left L
  rw [← hfin]
  exact (iso.toLinearEquiv.finrank_eq).symm

end RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

