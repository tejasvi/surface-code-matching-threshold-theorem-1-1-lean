module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_Z_9_1_1  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_X_9_1_1 : (stepItems 9 lit9.layout 1 1).all
    (fastFaultOK (fi 9 .X lit9) 2) = true := by decide +kernel
