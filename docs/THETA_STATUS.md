# Θ-stack status (ThetaDichotomyLvl + ThetaAlbaneseLvl)

## ✅ DONE (12-01): `RamanujanWeil.Arith.TFinal.deligneBound : RamanujanTau.DeligneBound`
File RamanujanWeil/Arith/TFinal_Deligne.lean. `#print axioms` → [propext, Classical.choice, Quot.sound].
DeligneBound.bound : ∀ p prime, τ(p)² ≤ 4·p¹¹ (τ = coefficient of q∏(1−q^k)^24, RamanujanWeil/Tau.lean).
Chain: thetaAlbaneseLvl_proved (A19 ∘ A10 = TAlbR10_A19 + TAlbR10_A10g2a) and thetaDichotomyLvl_proved
(T: h⁰=1 ⇒ t≠0; TDichR10_R3.theta_dichotomy_level_R3 ⇒ TDichR10_H7.theta_left_level_of_mult or R3) → deligneBound_of_lvl.
**Every n (12-01):** `RamanujanWeil.TauPort.abs_tau_le_divisors_uncond` |τ(n)| ≤ d(n)·n^{11/2} and `abs_tau_le_rpow_uncond`, std axioms (TauPort = RamanujanLean Hecke theory, 113 files ported to v4.34).
**Consequences (12-03):** Hafner's theorem for Δ, the prime number theorem for τ, sign changes of τ(p), Στ(n) ≪ x^{35/6+ε}, Voronoi, Selberg's coefficient bounds and the mollified second moment are unconditional (`TauPort/DeligneConsequences.lean`, 672 more RamanujanLean files ported; std axioms; [record](verification/deligne_consequences_2026_12_03.json)).
**Full build (12-01):** `lake build RamanujanWeil RamanujanWeil.Axioms RamanujanWeil.Arith.TFinalAxioms RamanujanWeil.TauPort.RPAxioms` 31316/31316 jobs, no errors.
**Dependencies:** uses AxiomMath Stacks (~205k constants) and Weil (241 constants) as proved foundations, not re-proved; see [DEPENDENCY_FOOTPRINT.md](DEPENDENCY_FOOTPRINT.md).
Caveat: builds with the local Stacks elaboration patch in docs/stacks_patches (explicit (Z := …) argument; no statement change).

Top reduction (PROVED, std axioms, verified): `TIface3_LevelProof.deligneBound_of_lvl :
(∀ p [Fact p.Prime] n, 1 ≤ n → ThetaDichotomyLvl (GF p n) ∧ ThetaAlbaneseLvl (GF p n)) → RamanujanTau.DeligneBound`.
LevelSectionDescentTw / LevelSectionDescentLvl PROVED (C19Final, TIface3).
Leaf specs: docs/THETA_DECOMPOSITION.json (albanese 20 leaves, dichotomy 27 leaves, audit restatements).
Compile ONLY via scripts/leanlock.sh; build missing Stacks modules with scripts/build_stacks_module.sh <Module>.

## Albanese (ThetaAlbaneseLvl)
| leaf | file | status |
|---|---|---|
| A1 theta normalization | TAlb1_A1 | proved, verified |
| A2 ψ^*L₀ ≅ L₀ | TAlbR2_A2 (+ TFix1_Comm commutativity-free) | proved, verified |
| A3 B as fppf-site object | TAlb2_A3 | proved, verified |
| A4 pointed curve map u | TAlbR2_A4 | proved, verified; TFix1 base-point bridge compiled 11-30 (std axioms) |
| A5 Mumford class + pullback | TAlbR3_A5 | proved, verified |
| A7 φ_B : B → J is a homomorphism | TAlbR5_A7 (isMonHom_phiB) | proved, verified |
| A9 adjunction deg(ι^*L₀)=2 | TAlbR4_A9final (invertibleCurveDegree_pullback_eq_two) + TAlbR4_DiffDeg (vendored 0C1A) | proved, std axioms (11-30); needs local Stacks patch docs/stacks_patches |
| A6 Mumford class has degree 0 | TAlbR4_A6 (hasDegreeZero_mumfordClass; [PreconnectedSpace B.left]) | proved, verified |
| A8 shift invariance of classifying map | TAlbR4_A8 (classifyingMap_cubeBilin_const) | proved, verified |
| A13a Abel sum surjective | TAlbR2_A13a | proved, verified |
| A13b K(J)=K(X×X)^{S₂} | TAlbR3_A13b + TAlbR7_A13b (range_sumAbel_eq_swap_fixed, isBirational_gam) | proved, verified (12-01) |
| A16 birational hom ⇒ iso | TAlbR2_A16 | proved, verified |
| A18 inverse mon-hom iso | TAlb0_A18 | proved, verified |
| A10 difference-map divisor | TAlbR6–R9_A10*, TAlbR10_A10g2a (differenceMapDivisor_of_theta) | proved, verified (12-01) |
| A12 π_B ∘ φ_B relation | TAlbR6_A12 (πB_comp_phiB, πB_comp_phiB_curveToB; takes ψ^*L₀≅L₀ from A2) | proved, verified (11-30) |
| A11 Riemann identity φ_B ∘ u = −aj | TAlbR7_A11 (curveToB_comp_phiB; hypothesis hD : DifferenceMapDivisor = A10's conclusion) | proved, verified (12-01; A10 now proved) |
| A14 Σ_u dominant, swap-invariant | TAlbR8_A14 (isDominant_sumU, range_sumU_subset_swap_fixed; hyps hD (A10), hB : dim B = 2) | proved, verified (12-01; A10 now proved) |
| A17 φ_B surjective | TAlbR8_A17 (surjective_phiB, surjective_phiB'; hyp hD) | proved, verified (12-01; A10 now proved) |
| A15 φ_B birational | TAlbR9_A15 (isBirational_phiB; hyps hD, hB) | proved, verified (12-01; A10 now proved) |
| A19 assembly ThetaAlbaneseLvl | TAlbR10_A19 (thetaAlbaneseLvl_of_A10) + TFinal.thetaAlbaneseLvl_proved | proved (12-01) |

## Dichotomy (ThetaDichotomyLvl)
| leaf | file | status |
|---|---|---|
| A1 abelian surface basics, ω_B ≅ 𝒪_B | TDich5_A1 + TDichR5_A1full (omega_trivial, Stacks 0FVV now built) | proved, std axioms (11-30) |
| A5 Θ effective Cartier, L·L = L·Θ | TDich3_A5 | proved, verified |
| P1 (M⊠M')² = 2 deg M deg M' | TDichR2_P1 | proved, verified |
| P2 (f^*L)² = deg f · L² | TDich4_P2 | proved, verified |
| P3 L·L = 2 on level quotient | TDichR4_P3 | proved, verified |
| G2 integral curves in B are Cartier | TDichR4_G2 (curve_cartier) | proved, verified |
| H3 genus-0 curves constant (level quotient) | TDichR4_H3 | proved, verified |
| A2 Serre symmetry χ(M^∨)=χ(M) | TDichR4_A2, A2Serre, TDichR5_A1full (chi_dual_eq_of_isInvertible) | proved, std axioms (11-30) |
| G1 theta trichotomy (1 comp deg 2 / double deg 1 / two deg 1) | TDichR5_G1 (theta_trichotomy_level) | proved, verified |
| N3 curve intersection numbers (C·D ≥ 0 etc.) | TDichR5_N3 (curve_int_nonneg; takes ¬ C ≤ D) | proved, verified |
| A3 2(χ(M)−χ(𝒪)) = M·M, even | TDichR5_A3 + TDichR5_A3full (unconditional via A1) | proved, std axioms (11-30), unconditional |
| N1 theorem of the square | TDichR2_N1 | proved, verified |
| N2 translates numerically equivalent | TDichR3_N2 | proved, verified |
| H2 genus-0 → genus-1 constant | TDichR3_H2 | proved, verified |
| H4 genus-1 curve ⊂ B is translated subgroup | TDichR3_H4 (elliptic_of_genus_one) | proved, std axioms (checked 11-30) |
| I0 (interface) | TIface1/2/3 | done (ThetaDichotomyLvl) |
| A4 2χ(O_Z(s)) = −M·M | TDichR6_A4 (chi_zeroScheme, chi_unit_eq_add_chi_zeroScheme) | proved, verified (11-30) |
| G3 Θ not a double curve (dichotomy level form) | TDichR6_G3 (not_double_level, theta_dichotomy_level) | proved, verified (11-30) |
| G4 Θ integral when 1 component | TDichR6_G4 (theta_integral_level) | proved, verified (11-30) |
| H1 genus Θ = 2 when integral | TDichR7_H1 (genus_theta_level, genus_theta_level_of_mult) | proved, verified (12-01) |
| R1 two components: C_i²=0, C₁·C₂=1 | TDichR7_R1 (two_comp_numbers_level) | proved, verified (12-01) |
| H5 integral Θ smooth or normalization genus ≤ 1 | TDichR8_H5 (theta_smooth_or_low_level[_of_mult]) | proved, verified (12-01) |
| H6 integral Θ: normalization genus ≥ 2 | TDichR9_H6 (not_low_genus_level, smooth_level_of_mult) | proved, verified (12-01) |
| R2 each component smooth genus 1, elliptic after translation | TDichR9_R2 (comp_elliptic_level) | proved, verified (12-01) |
| H7 theta curve packaging (left disjunct) | TDichR10_H7 (theta_left_level_of_mult) | proved, verified (12-01) |
| R3 B ≅ C₁ ⊗ C₂ | TDichR10_R3 (add_iso_level, theta_dichotomy_level_R3) | proved, verified (12-01) |
| T assembly ThetaDichotomyLvl | TFinal_Deligne.thetaDichotomyLvl_proved | proved (12-01) |
