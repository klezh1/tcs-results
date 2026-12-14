import SFM
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# SFM theorem signatures and dependency audit

Print the exact hypothesis of the conditional bridge. Audit every visible
declaration originating in an imported SFM module, including definitions.
Unproved fields of structures are hypotheses and do not become axioms.
-/

#check @SFM.PolicyCertificate.sfm_of_traces
#print SFM.PolicyCertificate.HasTraces
#print SFM.PolicyCertificate.Pathwise
#print SFM.PolicyCertificate.Estimates

open Lean in
run_cmd do
  let env ← getEnv
  let allow := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut statements : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if (`SFM).isPrefixOf mod then
      modules := modules + 1
      for name in md.constNames do
        let some ci := env.find? name | continue
        checked := checked + 1
        if ci.isTheorem then statements := statements + 1
        for ax in ← collectAxioms name do
          unless allow.contains ax do
            throwError "Unexpected axiom {ax} in {name}"
  if statements = 0 then throwError "No SFM theorem was checked"
  logInfo m!"SFM modules {modules}, visible declarations {checked}, theorem declarations {statements}. Only the three listed foundational axioms were allowed."

#print axioms SFM.Posterior.Model.expected_gap_identity
#print axioms SFM.Posterior.Model.common_prices
#print axioms SFM.Centerpoint.cubic_plan
#print axioms SFM.SignOracle.quartic_sign_base
#print axioms SFM.Kernels.sfm_transfer
#print axioms SFM.Discrete.comparison
#print axioms SFM.Radix.support
#print axioms SFM.Bucket.pilot_absolute
#print axioms SFM.Crossing.sparse_graph
#print axioms SFM.Movement.expected_lipschitz
#print axioms SFM.Ticks.History.matching_application
#print axioms SFM.Information.Journal.combined
#print axioms SFM.Information.Journal.payment
#print axioms SFM.Exclusion.initial_removal
#print axioms SFM.Epoch.Selections.exceptional
#print axioms SFM.Epoch.epoch_bound
#print axioms SFM.Folds.measured_window
#print axioms SFM.PressureAssembly.Probe.one_sided
#print axioms SFM.PressureAssembly.Probe.two_sided
#print axioms SFM.Competitor.visit_reserve
#print axioms SFM.Slab.Visit.zero_scale
#print axioms SFM.SlabSlack.Family.uniform_slack
#print axioms SFM.Budget.no_stagnation
#print axioms SFM.Budget.total_bound
#print axioms SFM.PolicyTrace.joint_truncate
#print axioms SFM.PolicyCertificate.correct_survives
#print axioms SFM.PolicyCertificate.sfm_of_traces
#print axioms SFM.PolicyTrace.conditional_tail
#print axioms SFM.SlabSlack.Family.uniform_of_signals
#print axioms SFM.SignMenu.compile
#print axioms SFM.SignMenu.cubic_plan
#print axioms SFM.SignMenu.quartic_plan
