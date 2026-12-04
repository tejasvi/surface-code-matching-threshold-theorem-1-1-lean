module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_13_2_1_5  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_Z_13_1_6 : (stepItems 13 lit13.layout 1 6).all
    (fastFaultOK (fi 13 .Z lit13) 2) = true := by decide +kernel
