module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_7_3_2_0  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_X_13_0_7 : (stepItems 13 lit13.layout 0 7).all
    (fastFaultOK (fi 13 .X lit13) 2) = true := by decide +kernel
