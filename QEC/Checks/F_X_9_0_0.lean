module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_13_2_1_10  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_X_9_0_0 : (stepItems 9 lit9.layout 0 0).all
    (fastFaultOK (fi 9 .X lit9) 2) = true := by decide +kernel
