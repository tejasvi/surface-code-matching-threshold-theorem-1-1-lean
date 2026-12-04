module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_X_3_1_0  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_Z_3_1_0 : (stepItems 3 lit3.layout 1 0).all
    (fastFaultOK (fi 3 .Z lit3) 2) = true := by decide +kernel
