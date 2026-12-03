import RamanujanWeil

/-! Combined public audit. Each section mirrors its focused audit so all five
groups can be checked with one load of the full dependency graph. -/

-- RamanujanWeil/Axioms.lean
section PublicAudit0

/-! Axiom audit of every headline (expected: `[propext, Classical.choice, Quot.sound]`). -/

#print axioms RamanujanTau.tau_two
#print axioms RamanujanTau.tau_three
#print axioms RamanujanTau.tau_five
#print axioms RamanujanWeil.isRoot_map_charpoly_of_isRoot_map_charpoly_restrict
#print axioms RamanujanWeil.norm_map_trace_restrict_le
#print axioms RamanujanWeil.nonempty_padic_ringHom_complex
#print axioms RamanujanWeil.norm_map_trace_le_of_stable
#print axioms RamanujanWeil.int_sq_le_of_stable
#print axioms RamanujanWeil.tau_sq_le_of_realization
#print axioms RamanujanWeil.deligneBound_of_realization
#print axioms RamanujanWeil.deligneBound_of_realization'
#print axioms RamanujanWeil.deligneBound_instance_of_realization
#print axioms Weil.satisfiesWeilEstimate

end PublicAudit0

-- RamanujanWeil/Arith/DeuringG7AJHeisAxioms.lean
section PublicAudit1

/-!
# Axiom audit: G7 Abel–Jacobi + Heisenberg

`docs/ARITH_DEURING_G7_AJHEIS.md`. Every declaration below depends only on
`[propext, Classical.choice, Quot.sound]`.
-/

open RamanujanWeil.Arith.Deuring.Geom.G7.DGeom

-- evaluation and zeros
#print axioms hasVal_trans
#print axioms eval_eq_zero_of_eigen
#print axioms mul_conj_eq_norm
#print axioms evPt_conj
#print axioms exists_zero
#print axioms right_eq_zero_of_left_const
-- Heisenberg
#print axioms exists_big_closure
#print axioms exists_common_eigenvector
#print axioms eigenPts
#print axioms two_nsmul_injOn
#print axioms thetaHeisenberg_of_torsion
-- Abel–Jacobi
#print axioms secEquiv
#print axioms ajEquiv
#print axioms abelJacobiMathlib_of_bridge
-- assembly
#print axioms torsion_of_aj
#print axioms thetaHeisenbergAll_of_aj
#print axioms dGeomGapsAll_of_aj
#print axioms abelJacobiAll_of_bridge
#print axioms dGeomGapsAll_of_bridge
#print axioms deligneBound_of_bridge

end PublicAudit1

-- RamanujanWeil/Arith/DeuringG7AmpleDescentAxioms.lean
section PublicAudit2

/-!
# Axiom audit for G7 ample descent (`docs/ARITH_DEURING_G7_AMPLE.md`)
-/

open RamanujanWeil.Arith.Deuring.Geom.G7.AmpleDescent

-- The Stacks input (0B5V, both directions)
#print axioms Stacks.AmpleFiniteSurjective.isAmple_of_isAmple_modulePullback
#print axioms Stacks.AmpleFiniteSurjective.isAmple_iff_isAmple_modulePullback

-- The G6 quotient (`DeuringG7AmpleDescent`)
#print axioms isFinite_glue_q
#print axioms isProper_glue_B
#print axioms isAmple_of_isAmple_pullback_glue
#print axioms isAmple_iff_isAmple_pullback_glue
#print axioms glueAmpleDescent

-- The seams and Deligne with ample descent discharged
#print axioms thetaLevelDescentGood_of_levelSectionDescent'
#print axioms thetaLevelDescentΨ_of_levelSectionDescentΨ'
#print axioms levelDescentSplitAll_of'
#print axioms deligneBound_of_levelDescent'

end PublicAudit2

-- RamanujanWeil/Arith/DeuringG7ThetaJAxioms.lean
section PublicAudit3

/-! Audit of `docs/ARITH_DEURING_G7_THETAJ.md`: every declaration below should depend only on
`[propext, Classical.choice, Quot.sound]`. -/

open RamanujanWeil.Arith.Deuring.Geom.G7.ThetaJ

#print axioms isTwist_J
#print axioms isTwist_tensor
#print axioms exists_isTwist_glue
#print axioms exists_twist
#print axioms exists_curve'
#print axioms exists_jacIso'
#print axioms comm_π_of_frobDefined
#print axioms isTwist_factor
#print axioms exists_factor_model
#print axioms prodJacModel_of_prodIso
#print axioms frobDefined_of_central
#print axioms thetaJacobianModel_of_gaps

end PublicAudit3

-- RamanujanWeil/Arith/DeuringG7G2Desc2CanonAxioms.lean
section PublicAudit4

/-! Audit of the genus-2 presentation-rigidity reduction. -/

open RamanujanWeil.Arith.Deuring.Geom.G7.Genus2Descent.Desc2

#print axioms frobQ_surjective
#print axioms pres_frob
#print axioms e₂_frob_eq_top
#print axioms frobFF_bijective
#print axioms genus2FrobCanonical_of_presRigid
#print axioms genus2FrobDescent_of_presRigid_of_fixed

end PublicAudit4

-- RamanujanWeil/Arith/TFinalAxioms.lean
section PublicAuditFinal

/-! The unconditional Deligne bound (2026-12-01). -/

#print axioms RamanujanWeil.Arith.TFinal.deligneBound
#print axioms RamanujanWeil.Arith.TFinal.thetaDichotomyLvl_proved
#print axioms RamanujanWeil.Arith.TFinal.thetaAlbaneseLvl_proved
#print axioms RamanujanWeil.Arith.TFinal.a10Statement
#print axioms RamanujanWeil.Arith.Deuring.Geom.G7.LevelIface.deligneBound_of_lvl

end PublicAuditFinal

-- RamanujanWeil/TauPort/RPAxioms.lean
section PublicAuditRP

/-! Ramanujan–Petersson for every `n` (2026-12-01). -/

#print axioms RamanujanWeil.TauPort.abs_tau_le_divisors_uncond
#print axioms RamanujanWeil.TauPort.abs_tau_le_rpow_uncond

end PublicAuditRP

section PublicAuditDeligneConsequences

/-! Consequences of Deligne's bound, made unconditional by `RamanujanWeil.Arith.TFinal.deligneBound`
(2026-12-03; `RamanujanWeil/TauPort/DeligneConsequences.lean`). -/

#print axioms RamanujanTau.HafnerFinal.tauL_positive_proportion_uncond
#print axioms RamanujanTau.WienerIkehara.tau_PNT_uncond
#print axioms RamanujanTau.WienerIkehara.tau_PNT_tau_uncond
#print axioms RamanujanTau.EigenformEdge.tau_PNT_recovered_uncond
#print axioms RamanujanTau.TauPNT.tau_prime_sign_changes_uncond
#print axioms RamanujanTau.TauSignsQuant.tau_pos_mass_uncond
#print axioms RamanujanTau.TauSignsQuant.tau_neg_mass_uncond
#print axioms RamanujanTau.TauSignsQuant.tau_pos_count_uncond
#print axioms RamanujanTau.TauSignsQuant.tau_neg_count_uncond
#print axioms RamanujanTau.VoronoiPointwise.tau_partial_sum_35_6_uncond
#print axioms RamanujanTau.VoronoiPointwise.tau_voronoi_pointwise_uncond
#print axioms RamanujanTau.VoronoiPointwise.short_uncond
#print axioms RamanujanTau.SelbergCoeffs.abs_alpha_le_one_uncond
#print axioms RamanujanTau.SelbergCoeffs3.selberg_two_sided_uncond
#print axioms RamanujanTau.QFProof5.mv2_uncond

end PublicAuditDeligneConsequences
