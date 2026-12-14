module
import JRP
import Sketch
import Precision

#check @JRP.Upper.universal_configuration_round
#check @JRP.Upper.configuration_round
#check @JRP.coverage_gap
#check @JRP.Oracle.oracle_lower

#print axioms JRP.Upper.universal_configuration_round
#print axioms JRP.Upper.configuration_round
#print axioms JRP.selector_lower
#print axioms JRP.coverage_gap
#print axioms JRP.Oracle.oracle_lower

#check @Sketch.monotone_sketch
#check @Sketch.monotone_sketch_lower
#print axioms Sketch.monotone_sketch
#print axioms Sketch.monotone_sketch_lower

#check @Precision.near_integral_cover
#print axioms Precision.near_integral_cover
#check @Precision.near_integral_packing
#print axioms Precision.near_integral_packing
#check @Precision.Triple.triple_cover
#print axioms Precision.Triple.triple_cover

#check @Precision.Det.log_det_sparse
#print axioms Precision.Det.log_det_sparse
#check @Precision.Det.log_det_real
#print axioms Precision.Det.log_det_real
#check @Precision.Det.log_det_irregular
#print axioms Precision.Det.log_det_irregular

#check @Precision.Plane.equality_iff
#print axioms Precision.Plane.equality_iff
#check @Precision.Plane.blocks_attain
#print axioms Precision.Plane.blocks_attain
