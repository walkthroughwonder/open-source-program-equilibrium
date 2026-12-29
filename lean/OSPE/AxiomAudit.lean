import OSPE.GLModal
import OSPE.CoreIR
import OSPE.Soundness
import OSPE.Oesterheld
import OSPE.GasProbe

-- Zero-trust kernel axiom audit across all 72 main theorems
-- (16 GLModal + 21 Soundness + 23 Oesterheld + 12 GasProbe/N-Player v1.1).
-- Expected: strictly subset of {propext, Quot.sound, Classical.choice} (ZERO sorryAx, ZERO custom axioms).
#print axioms OSPE.GLModal.GLFrame.irrefl
#print axioms OSPE.GLModal.gl_lob_theorem
#print axioms OSPE.GLModal.gl_modal_fixed_point_unique
#print axioms OSPE.GLModal.barasz_thm47_rank0_impossibility
#print axioms OSPE.GLModal.evalGL_iff_satGL_natChain
#print axioms OSPE.GLModal.gl_FB_vs_FB
#print axioms OSPE.GLModal.gl_PB_vs_CB
#print axioms OSPE.GLModal.gl_PB_vs_FB
#print axioms OSPE.GLModal.gl_PB_vs_PB
#print axioms OSPE.GLModal.gl_PB_vs_WFB2_limit
#print axioms OSPE.GLModal.gl_WFB2_vs_PB_limit
#print axioms OSPE.GLModal.gl_FB_vs_WFB2_limit
#print axioms OSPE.GLModal.gl_WFB2_vs_WFB2
#print axioms OSPE.GLModal.gl_TB_vs_CB
#print axioms OSPE.GLModal.gl_TB_vs_PB
#print axioms OSPE.GLModal.gl_JB_equiv_FB
#print axioms OSPE.Soundness.checkDirect_sound
#print axioms OSPE.Soundness.findDirect_complete
#print axioms OSPE.Soundness.searchDef_complete
#print axioms OSPE.Soundness.searchCoop_emits_verified
#print axioms OSPE.Soundness.searchCoop_complete
#print axioms OSPE.Soundness.verifyProof_sound
#print axioms OSPE.Soundness.searchCoop_sound
#print axioms OSPE.Soundness.verifyDef_sound
#print axioms OSPE.Soundness.searchDef_sound
#print axioms OSPE.Soundness.verifyProof_rejects_forged_defectbot
#print axioms OSPE.Soundness.verifyProof_rejects_forged_gasbomb
#print axioms OSPE.Soundness.fairbot_unexploitable
#print axioms OSPE.Soundness.param_lob_unexploitable
#print axioms OSPE.Soundness.prudentbot_unexploitable
#print axioms OSPE.Soundness.prudentbot_defects_against_coopbot
#print axioms OSPE.Soundness.fairbot_exact_threshold
#print axioms OSPE.Soundness.fixed_fairbot_impossibility
#print axioms OSPE.Soundness.param_lob_universal_padding
#print axioms OSPE.Soundness.fairbot_egfb_gas_cliff
#print axioms OSPE.Soundness.justbot_exploited_witness
#print axioms OSPE.Soundness.naive_sim_exploited_by_gasbomb
#print axioms OSPE.Oesterheld.egfb_vs_defectbot_exact_count
#print axioms OSPE.Oesterheld.egfb_symmetric_self_exact_depth
#print axioms OSPE.Oesterheld.egfb_vs_coopbot_always_coop
#print axioms OSPE.Oesterheld.egfb_toC_exploited_by_delayDefect
#print axioms OSPE.Oesterheld.oesterheld_indep_vs_additive_gap
#print axioms OSPE.Oesterheld.oesterheld_indep_eq_corr_of_additive
#print axioms OSPE.Oesterheld.oesterheld_finite_depth_impossibility_dichotomy
#print axioms OSPE.Oesterheld.oesterheld_nash_exact_boundary
#print axioms OSPE.Oesterheld.oesterheld_threshold_gap_identity
#print axioms OSPE.Oesterheld.oesterheld_randomized_deviation_iff
#print axioms OSPE.Oesterheld.oesterheld_axelrod_counterexample
#print axioms OSPE.Oesterheld.oesterheld_general_d_db_resist_iff
#print axioms OSPE.Oesterheld.oesterheld_general_d_db_resist_monotone
#print axioms OSPE.Oesterheld.oesterheld_general_d_db_resist_strict_ceiling
#print axioms OSPE.Oesterheld.oesterheld_two_thirds_impossible_finite_d
#print axioms OSPE.Oesterheld.oesterheld_small_d_zero_plateau
#print axioms OSPE.Oesterheld.nat_bernoulli_ratio
#print axioms OSPE.Oesterheld.oesterheld_critical_depth_exists
#print axioms OSPE.Oesterheld.oesterheld_eta_nash_bound
#print axioms OSPE.Oesterheld.oesterheld_finite_depth_impossibility_d1
#print axioms OSPE.Oesterheld.oesterheld_finite_depth_boundary_d2
#print axioms OSPE.Oesterheld.oesterheld_concrete_critical_depths
#print axioms OSPE.Oesterheld.oesterheld_prudentbot_compat_boundary
#print axioms OSPE.GasProbe.gasProbe_inner_always_cooperates
#print axioms OSPE.GasProbe.egfb_halts_at_fuel_3
#print axioms OSPE.GasProbe.egfb_toC_halts_at_fuel_3
#print axioms OSPE.GasProbe.egfb_cooperates_against_gasProbe
#print axioms OSPE.GasProbe.gasProbe_defects_against_egfb
#print axioms OSPE.GasProbe.egfb_universally_exploited_by_gasProbe
#print axioms OSPE.GasProbe.egfb_toC_universally_exploited_by_gasProbe
#print axioms OSPE.GasProbe.proof_carrying_immune_to_gasProbe
#print axioms OSPE.GasProbe.nplayer_general_d_db_resist_iff
#print axioms OSPE.GasProbe.nplayer_ceiling_fails_finite_d
#print axioms OSPE.GasProbe.nplayer_db_payoff_strictly_decreases
#print axioms OSPE.GasProbe.nplayer_concrete_n3_witness
