import RamanujanWeil.Arith.DeuringG7LevelSect

/-!
# Axiom audit for G7 level sections (`docs/ARITH_DEURING_G7_LEVELSECT.md`)
-/

open RamanujanWeil.Arith.Deuring.Geom.G7.LevelSect

-- Finding 1: `LevelSectionDescent ↔ GlueLevelPolarized`
#print axioms glueLevelPolarized_of_levelSectionDescent
#print axioms levelSectionDescent_of_glueLevelPolarized
#print axioms levelSectionDescent_iff

-- `#Γ_n = #E[ℓⁿ⁺¹]`
#print axioms grHom_injective
#print axioms natCard_Γ

-- Finding 2: `GlueH0Mul ∧ LevelPullbackClass ⇒ LevelSectionDescent`
#print axioms glueLevelPolarized_of_h0Mul
#print axioms levelSectionDescent_of_h0Mul
#print axioms levelPullbackClass_of_glueLevelPolarized

-- The chain to Deligne
#print axioms deligneBound_of_levelSect
