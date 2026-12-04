module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_X_13_1_3  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_X_13_0_3 : (stepItems 13 lit13.layout 0 3).all
    (fastFaultOK (fi 13 .X lit13) 2) = true := by decide +kernel
