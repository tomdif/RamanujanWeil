import RamanujanWeil.Arith.ChartDedekind
import RamanujanWeil.Arith.ChartSpecClassGroup
import RamanujanWeil.Arith.ChartBaseChangeScheme

/-! Audit for the chart files of `ChartDivisorClass`: standard axioms only. -/

open RamanujanWeil.ChartDedekind RamanujanWeil.ChartOrder RamanujanWeil.ChartClassGroup
  RamanujanWeil.ChartBaseChange

#print axioms isDedekindDomain_of_isElliptic
#print axioms ordHom_spec_global
#print axioms ordHom_germ_of_isOpenImmersion
#print axioms divClass_divOfIdeal
#print axioms divClass_divOfIdeal_span
#print axioms coheight_eq_one
#print axioms ord_spec_eq_cnt
#print axioms dvMap_closedPointDivisorOfUnit
#print axioms specClassMap_single
#print axioms coordinateRingTensorEquiv
#print axioms isOpenImmersion_chartL
