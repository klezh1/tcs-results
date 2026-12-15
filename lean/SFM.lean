module

public import SFM.Subquadratic
public import SFM.BucketAccuracy
public import SFM.CenterUpdateCommonDesign
public import SFM.CenterUpdateWeights
public import SFM.CrossingTransfer
public import SFM.EpochControl
public import SFM.EpochCountsBounded
public import SFM.EpochCountsPriorityBound
public import SFM.ExperimentBudget
public import SFM.FairBits
public import SFM.FiniteMenuFair
public import SFM.FiniteMenuRecipe
public import SFM.FoldsWindow
public import SFM.InternalPriceLaunch
public import SFM.MeasuredSampleRefine
public import SFM.PolicyCertificate
public import SFM.PolicyPrefix
public import SFM.PressureAssembly
public import SFM.RelativeGainInclude
public import SFM.RelativeGainStation
public import SFM.RestrictionAuditMerges
public import SFM.SignMenu
public import SFM.SlabSignals
public import SFM.TickMatches

/-!
# Exact submodular minimization

`SFM.subquadratic_fair_bits` states the full query bound over Boolean strings.
`SFM.subquadratic_affine` gives finite affine branching, and
`SFM.subquadratic_exact_search` supplies the hypothesis of the certified
search for all sufficiently large ground sets. See `docs/1.md` for the
proof map and the separate scope of the running-time appendix.
-/
