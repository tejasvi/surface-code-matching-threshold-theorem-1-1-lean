module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_X_3_1_5  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_X_5_0_0 : (stepItems 5 lit5.layout 0 0).all
    (fastFaultOK (fi 5 .X lit5) 2) = true := by decide +kernel
