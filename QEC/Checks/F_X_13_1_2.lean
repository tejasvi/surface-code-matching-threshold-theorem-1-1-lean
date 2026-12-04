module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_13_2_2_1  -- build order only
import QEC.Checks.F_Z_3_fin  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_X_13_1_2 : (stepItems 13 lit13.layout 1 2).all
    (fastFaultOK (fi 13 .X lit13) 2) = true := by decide +kernel
