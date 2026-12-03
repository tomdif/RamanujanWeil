import RamanujanWeil.Arith.DeuringG7AmpleDescent
import RamanujanWeil.Arith.ChartDivisorClassProof
import RamanujanWeil.Arith.DeuringG7LevelSect
import RamanujanWeil.Arith.DeuringG7FrobCentral
import RamanujanWeil.Arith.DeuringG7G2Rigid
import RamanujanWeil.Arith.DeuringG7PrincipalFin
import RamanujanWeil.Arith.Genus2HypUniqueProof

/-!
# Deligne's bound: the current frontier in one statement (2026-11-25)

With `ChartDivisorClass` proved (`ChartDivisorClassProof.picClassBridgeAll`), the class-group
bridge, Abel–Jacobi and Heisenberg inputs are discharged. `deligneBound_of_frontier` states the
bound from exactly the remaining named inputs:

* `GlueH0Mul` — `h⁰(q^*M) = #Γ · h⁰(M)` along a level quotient (`ARITH_DEURING_G7_LEVELSECT.md`);
* `LevelPullbackClass K` — `𝒪(N·O) ⊠ 𝒪(N·O)'` descends along the level quotient;
* `ThetaDichotomy K`, `ThetaFrobStable K`, `ThetaAlbanese K` — the theta/Jacobian model
  (`ARITH_DEURING_G7_FROBCENTRAL.md`);
genus-2 descent (`Genus2HypUnique`, `Genus2HypNormal`, `Genus2FixedModel`) is proved
(`Genus2HypUniqueProof.lean`, `Rigid.genus2FrobDescent`, 2026-11-25);

at every finite field `K = GF(p, n)`.
-/

open RamanujanWeil.Arith.Deuring.Geom RamanujanWeil.Arith.Deuring.Geom.G7
open RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

namespace RamanujanWeil.Arith.Deuring.Geom.G7.Frontier

/-- **Deligne's bound from four named inputs**: module descent along the level quotients
(`LevelSectionDescent`, via Galois descent) and the theta/Jacobian model. -/
theorem deligneBound_of_frontier' (h : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 1 ≤ n →
      letI : Fintype (GaloisField p n) := Fintype.ofFinite _
      LevelDescent.LevelSectionDescent (GaloisField p n) ∧
      ThetaJ.ThetaDichotomy (GaloisField p n) ∧ ThetaJ.ThetaFrobStable (GaloisField p n) ∧
      ThetaJ.ThetaAlbanese (GaloisField p n)) :
    RamanujanTau.DeligneBound :=
  AmpleDescent.deligneBound_of_levelDescent' fun p _ n hn => by
    letI : Fintype (GaloisField p n) := Fintype.ofFinite _
    obtain ⟨hL, hΘ, hS, hJ⟩ := h p n hn
    exact ⟨dGeomGapsAll_of_bridge PicBridge.picClassBridgeAll, hL,
      PrincipalFin.principalFiniteness_of_thetaJacobianModel
        (FrobCentral.thetaJacobianModel_of_gaps3 (GaloisField p n) hΘ hS hJ)
        (Genus2Descent.Rigid.genus2FrobDescent (GaloisField p n))⟩

/-- **Deligne's bound from the remaining named inputs.** -/
theorem deligneBound_of_frontier (hH : LevelSect.GlueH0Mul.{0})
    (h : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 1 ≤ n →
      letI : Fintype (GaloisField p n) := Fintype.ofFinite _
      LevelSect.LevelPullbackClass (GaloisField p n) ∧
      ThetaJ.ThetaDichotomy (GaloisField p n) ∧ ThetaJ.ThetaFrobStable (GaloisField p n) ∧
      ThetaJ.ThetaAlbanese (GaloisField p n)) :
    RamanujanTau.DeligneBound :=
  LevelSect.deligneBound_of_levelSect ⟨hH, fun p _ n hn => by
    letI : Fintype (GaloisField p n) := Fintype.ofFinite _
    obtain ⟨hC, hΘ, hS, hJ⟩ := h p n hn
    exact ⟨dGeomGapsAll_of_bridge PicBridge.picClassBridgeAll, hC,
      PrincipalFin.principalFiniteness_of_thetaJacobianModel
        (FrobCentral.thetaJacobianModel_of_gaps3 (GaloisField p n) hΘ hS hJ)
        (Genus2Descent.Rigid.genus2FrobDescent (GaloisField p n))⟩⟩

end RamanujanWeil.Arith.Deuring.Geom.G7.Frontier

#print axioms RamanujanWeil.Arith.Deuring.Geom.G7.Frontier.deligneBound_of_frontier
#print axioms RamanujanWeil.Arith.Deuring.Geom.G7.Frontier.deligneBound_of_frontier'
