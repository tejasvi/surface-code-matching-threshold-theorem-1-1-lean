module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_Z_5_1_5  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_X_5_1_5 : (stepItems 5 lit5.layout 1 5).all
    (fastFaultOK (fi 5 .X lit5) 2) = true := by decide +kernel
