module

public import SFM
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-!
# SFM theorem signatures and dependency audit

Print the unrestricted query theorem, the value-oracle semantics and
the specification of the search. Audit all visible SFM declarations,
including definitions. The separate trace interface remains available.
-/

#check @SFM.subquadratic_fair_bits
#check @SFM.subquadratic_explicit
#check @SFM.subquadratic_sfm
#check @SFM.subquadratic_affine
#check @SFM.subquadratic_exact_search
#check @SFM.subquadratic_all_sizes
#check @SFM.subquadratic_uniform
#print SFM.ValueTree
#print SFM.ValueTree.run
#print SFM.ValueTree.Affine.Solves
#print SFM.ValueTree.Affine.read
#print SFM.ValueTree.Affine.Search.ExactAbove
#print SFM.ValueTree.Affine.Search.Uniform
#check @SFM.ValueTree.Affine.Search.exact_certified
#check @SFM.ValueTree.Affine.Search.certified

open Lean in
set_option maxHeartbeats 20000000 in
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
        if ← Elab.Command.liftTermElabM do Lean.Meta.isProp ci.type then
          statements := statements + 1
        for ax in ← collectAxioms name do
          unless allow.contains ax do
            throwError "Unexpected axiom {ax} in {name}"
  if statements = 0 then throwError "No SFM proposition was checked"
  logInfo m!"SFM modules {modules}, visible declarations {checked}, proposition-valued declarations {statements}. Only the three listed foundational axioms were allowed."

#print axioms SFM.subquadratic_fair_bits
#print axioms SFM.subquadratic_explicit
#print axioms SFM.subquadratic_sfm
#print axioms SFM.subquadratic_affine
#print axioms SFM.subquadratic_exact_search
#print axioms SFM.subquadratic_all_sizes
#print axioms SFM.subquadratic_uniform
#print axioms SFM.ValueTree.Affine.Search.exact_certified
#print axioms SFM.ValueTree.Affine.Search.certified
#print axioms SFM.ValueTree.Affine.Search.correct
#print axioms SFM.Prior.Control.sufficient
#print axioms SFM.Prior.Control.sparse_maintenance
#print axioms SFM.Prior.Control.Station.FrontLaw.Pilots.supply_word
#print axioms SFM.Prior.Control.Station.FrontLaw.Pilots.lock
#print axioms SFM.Prior.Control.Station.split_rows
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
