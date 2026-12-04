module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_X_5_0_0  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_Z_5_0_0 : (stepItems 5 lit5.layout 0 0).all
    (fastFaultOK (fi 5 .Z lit5) 2) = true := by decide +kernel
