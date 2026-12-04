module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_13_1_1_10  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_X_5_1_1 : (stepItems 5 lit5.layout 1 1).all
    (fastFaultOK (fi 5 .X lit5) 2) = true := by decide +kernel
