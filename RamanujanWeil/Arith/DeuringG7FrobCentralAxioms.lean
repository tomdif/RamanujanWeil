import RamanujanWeil.Arith.DeuringG7FrobCentral

/-! Audit of `docs/ARITH_DEURING_G7_FROBCENTRAL.md`: every declaration below should depend only on
`[propext, Classical.choice, Quot.sound]`. -/

open RamanujanWeil.Arith.Deuring.Geom.G7.FrobCentral

#print axioms epi_absoluteFrobenius
#print axioms epi_absoluteFrobeniusPow
#print axioms absFrobEpi
#print axioms exists_pTorsion
#print axioms torsion_addEquiv
#print axioms exists_scalar
#print axioms natCard_torsion
#print axioms comm_of_good
#print axioms injective_of_isTwist
#print axioms frobeniusCentral
#print axioms thetaJacobianModel_of_gaps3
