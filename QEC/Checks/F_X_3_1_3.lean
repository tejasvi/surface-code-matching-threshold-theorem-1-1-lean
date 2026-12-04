module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_X_3_0_3  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_X_3_1_3 : (stepItems 3 lit3.layout 1 3).all
    (fastFaultOK (fi 3 .X lit3) 2) = true := by decide +kernel
