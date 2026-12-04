module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_9_1_1_1  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_X_7_0_4 : (stepItems 7 lit7.layout 0 4).all
    (fastFaultOK (fi 7 .X lit7) 2) = true := by decide +kernel
