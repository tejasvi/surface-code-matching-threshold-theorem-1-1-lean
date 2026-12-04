module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_13_1_0_4  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_X_7_0_5 : (stepItems 7 lit7.layout 0 5).all
    (fastFaultOK (fi 7 .X lit7) 2) = true := by decide +kernel
