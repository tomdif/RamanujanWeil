import RamanujanWeil.Arith.DeuringG7G2Rigid

/-!
# Axiom audit: `DeuringG7G2Rigid*`

Every declaration below must depend only on `[propext, Classical.choice, Quot.sound]`.
-/

open RamanujanWeil.Arith.Deuring.Geom.G7.Genus2Descent.Rigid

#print axioms homog
#print axioms aeval_homog
#print axioms natDegree_homog_le
#print axioms natDegree_le_of_aeval_eq
#print axioms isIntegralElem_of_quad
#print axioms exists_cubic_of_quad
#print axioms mob_of_mem
#print axioms rigid_of_normal
#print axioms pres_inv_zero
#print axioms fromSpecStalk_comp_eq
#print axioms functionFieldMap_algebraMap
#print axioms comp_eq_of_fixed
#print axioms genus2FixedDescent_of_model
#print axioms genus2PresRigid_of_unique_of_normal
#print axioms genus2FrobDescent_of_unique_of_normal_of_model
