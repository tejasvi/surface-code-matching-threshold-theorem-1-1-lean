module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_X_13_1_1_0  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_X_9_0_1 : (stepItems 9 lit9.layout 0 1).all
    (fastFaultOK (fi 9 .X lit9) 2) = true := by decide +kernel
