module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_X_13_0_2  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_Z_13_1_2 : (stepItems 13 lit13.layout 1 2).all
    (fastFaultOK (fi 13 .Z lit13) 2) = true := by decide +kernel
