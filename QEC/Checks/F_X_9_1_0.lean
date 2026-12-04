module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_9_1_1_4  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_X_9_1_0 : (stepItems 9 lit9.layout 1 0).all
    (fastFaultOK (fi 9 .X lit9) 2) = true := by decide +kernel
