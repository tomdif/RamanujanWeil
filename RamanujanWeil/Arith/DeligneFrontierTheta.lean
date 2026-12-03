import RamanujanWeil.Arith.DeligneFrontier
import RamanujanWeil.Arith.B7Final

/-!
# Deligne's bound from the three Θ inputs

`LevelSectionDescent` is now proved (`B7Final.levelSectionDescent_proved`), so Deligne's bound
reduces to `ThetaDichotomy`, `ThetaFrobStable` and `ThetaAlbanese` over the finite fields.
-/

namespace RamanujanWeil.Arith.Deuring.Geom.G7

/-- **Deligne's bound from the three Θ inputs.** -/
theorem deligneBound_of_theta (h : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 1 ≤ n →
      letI : Fintype (GaloisField p n) := Fintype.ofFinite _
      ThetaJ.ThetaDichotomy (GaloisField p n) ∧ ThetaJ.ThetaFrobStable (GaloisField p n) ∧
      ThetaJ.ThetaAlbanese (GaloisField p n)) :
    RamanujanTau.DeligneBound :=
  Frontier.deligneBound_of_frontier' fun p _ n hn => by
    letI : Fintype (GaloisField p n) := Fintype.ofFinite _
    exact ⟨DGeom.PicBridge.levelSectionDescent_proved (GaloisField p n), h p n hn⟩

end RamanujanWeil.Arith.Deuring.Geom.G7

