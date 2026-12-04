module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_Z_7_0_7  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_X_7_1_7 : (stepItems 7 lit7.layout 1 7).all
    (fastFaultOK (fi 7 .X lit7) 2) = true := by decide +kernel
