module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_X_5_2_2_1  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_Z_7_1_7 : (stepItems 7 lit7.layout 1 7).all
    (fastFaultOK (fi 7 .Z lit7) 2) = true := by decide +kernel
