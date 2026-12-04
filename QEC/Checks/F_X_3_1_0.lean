module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_Z_13_fin  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_X_3_1_0 : (stepItems 3 lit3.layout 1 0).all
    (fastFaultOK (fi 3 .X lit3) 2) = true := by decide +kernel
