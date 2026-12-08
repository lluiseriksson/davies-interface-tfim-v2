/-
  AuditAxioms.lean
  Independent axiom audit for all 39 substantive theorems in DaviesInterfaceLemmas.
  Confirms every endpoint uses strictly standard Lean axioms within
  [propext, Classical.choice, Quot.sound] with 0 sorry, 0 native_decide.
-/
import DaviesInterfaceLemmas

open DaviesInterfaceLemmas

-- Core rational & Cauchy–Schwarz lemmas (3)
#print axioms RatQ.weighted_young_sq
#print axioms cauchy_schwarz_finSum
#print axioms mTrace_mul_comm

-- KMS inner product & Lamb shift (4)
#print axioms kmsInner_eq_doubleSum_ij
#print axioms kmsNormSq_nonneg
#print axioms kmsNormSq_comm_le_young
#print axioms lambShift_dirichlet_zero

-- Exact ω = 0 & Bohr-channel Davies theorems (11)
#print axioms omega0_dirichlet_identity
#print axioms BohrPair.StS_commutes_with_s
#print axioms BohrPair.SSt_commutes_with_s
#print axioms BohrPair.pair_gibbs_stationary
#print axioms BohrPair.bohr_jump_kms_identity
#print axioms BohrPair.bohr_left_anticomm_kms_identity
#print axioms BohrPair.bohr_right_anticomm_kms_identity
#print axioms BohrPair.pair_exact_weighted_commutator_identity
#print axioms BohrPair.pair_dirichlet_nonneg
#print axioms davies_full_weighted_commutator_identity
#print axioms witness_floor_lower_bound

-- Sharp KMS multiplication, λ_min-free global Bohr bound, & spatial tail suppression (9)
#print axioms kms_left_mul_bound
#print axioms kms_right_mul_bound
#print axioms kms_comm_bound
#print axioms bohr_global_comm_bound_lambda_min_free
#print axioms hs_normSq_le_inv_lambda_min_kms
#print axioms op_normSq_le_hs_normSq
#print axioms near_tail_commutator_reduction
#print axioms envelope_suppression_op_tail
#print axioms envelope_suppression_kms_tail

-- Exact KMS–BKM Coherence-Rate Bridge & Bohr-sector invariance (6)
#print axioms bohr_sector_invariance_jump
#print axioms kms_bkm_sector_inner_scaling
#print axioms kms_bkm_single_sector_rate_identity
#print axioms kms_bkm_multisector_comparison
#print axioms operational_witness_rate_bridge
#print axioms eigenmode_rate_identity

-- Concrete machine-checked counterexamples & witnesses on RatQ (6)
#print axioms counterexample_v1_unweighted_qubit
#print axioms counterexample_v1_wrong_sign_neg_dirichlet
#print axioms counterexample_v1_wrong_boltzmann_factor
#print axioms counterexample_kms_mul_saturation
#print axioms counterexample_v1_lemma46_2site_pythagorean_tfim
#print axioms counterexample_prop61_omega0_vanishing
