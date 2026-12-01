import RamanujanWeil.Arith.DeuringG7PicBridgeJac

/-!
# Audit: the class-group bridge reduced to the divisor-level bridge

`docs/ARITH_DEURING_G7_PICBRIDGE.md`. Every declaration below depends only on
`[propext, Classical.choice, Quot.sound]`.
-/

open RamanujanWeil.Arith.Deuring.Geom.G7.DGeom.PicBridge

#print axioms secPt
#print axioms ker_section
#print axioms pull_family
#print axioms jacobianPoints_aj
#print axioms fvpOf_zero
#print axioms picClassBridge_of_chartDivisorClass
#print axioms picClassBridgeAll_of_chartDivisorClass
