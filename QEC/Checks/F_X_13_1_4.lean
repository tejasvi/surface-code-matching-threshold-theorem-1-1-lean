module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_Z_13_0_4  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_X_13_1_4 : (stepItems 13 lit13.layout 1 4).all
    (fastFaultOK (fi 13 .X lit13) 2) = true := by decide +kernel
