import RamanujanWeil.Arith.TAlbR10_A10g2a
import RamanujanWeil.Arith.TAlbR10_A19
import RamanujanWeil.Arith.TDichR10_H7
import RamanujanWeil.Arith.TDichR10_R3
import RamanujanWeil.Arith.TIface3_LevelProof

/-!
# Final assembly: `ThetaAlbaneseLvl`, `ThetaDichotomyLvl`, and `RamanujanTau.DeligneBound`

* `a10Statement`: leaf A10 in packaged form (`TAlbR10.differenceMapDivisor_of_theta`).
* `thetaAlbaneseLvl_proved`: A19 (`TAlbR10.thetaAlbaneseLvl_of_A10`) applied to it.
* `thetaDichotomyLvl_proved`: leaf T. A nonzero section `t` of the level polarization exists
  (`h⁰ = 1`); the G3 dichotomy, refined by R3, gives either one component of multiplicity one
  (then G4 + H1 + H5 + H6 + H7 give the theta curve) or `B ≅ C₁ × C₂`.
* `deligneBound`: `TIface3_LevelProof.deligneBound_of_lvl`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace RamanujanWeil.Arith.TFinal

open RamanujanWeil.Arith.Deuring.Geom.G7.LevelIface

/-- **Leaf A10, packaged** (`A10Statement`), from `differenceMapDivisor_of_theta`. -/
theorem a10Statement (K : Type u) [Field K] [Fintype K] : TAlbR10.A10Statement K := by
  intro B _ _ _ hB T S hX hk f hf _ _ _ _ _ _ L₀ hL s₀ hs₀ j hj
  exact TAlbR10.differenceMapDivisor_of_theta T S hX hk f hf hB L₀ hL s₀ hs₀ j hj

/-- **`ThetaAlbaneseLvl`, unconditionally.** -/
theorem thetaAlbaneseLvl_proved (K : Type u) [Field K] [Fintype K] : ThetaAlbaneseLvl K :=
  TAlbR10.thetaAlbaneseLvl_of_A10 (a10Statement K)

/-- **Leaf T: `ThetaDichotomyLvl`, unconditionally.** -/
theorem thetaDichotomyLvl_proved (K : Type u) [Field K] [Fintype K] : ThetaDichotomyLvl K := by
  intro W W' _ _ S S' _ _ _ ℓ hℓ _ hk v hv n G P
  let _ := Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule
    (AlgebraicClosure K) G.B.left P.L
  have hpos : 0 < Module.finrank (AlgebraicClosure K) Γ(P.L, ⊤) := by
    have h := P.h0
    unfold H0One at h
    omega
  have := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨t, ht⟩ := exists_ne (0 : Γ(P.L, ⊤))
  rcases Deuring.Geom.G7.TDichR10R3.theta_dichotomy_level_R3 hℓ hk P t ht with
    ⟨W, hW, hm, -⟩ | h
  · exact Or.inl (Deuring.Geom.G7.TDichR10H7.theta_left_level_of_mult hℓ hk P t ht ⟨W, hW, hm⟩)
  · exact Or.inr h

/-- **Deligne's bound `|τ(p)| ≤ 2 p^{11/2}`**, through the level-quotient route. -/
theorem deligneBound : RamanujanTau.DeligneBound :=
  deligneBound_of_lvl fun p _ n _ =>
    letI : Fintype (GaloisField p n) := Fintype.ofFinite _
    ⟨thetaDichotomyLvl_proved _, thetaAlbaneseLvl_proved _⟩

end RamanujanWeil.Arith.TFinal
