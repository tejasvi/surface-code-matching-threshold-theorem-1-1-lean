module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_X_13_2_2_6  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_Z_7_1_4 : (stepItems 7 lit7.layout 1 4).all
    (fastFaultOK (fi 7 .Z lit7) 2) = true := by decide +kernel
