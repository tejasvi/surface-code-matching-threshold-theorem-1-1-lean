module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_Z_3_1_5  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_X_3_0_5 : (stepItems 3 lit3.layout 0 5).all
    (fastFaultOK (fi 3 .X lit3) 2) = true := by decide +kernel
