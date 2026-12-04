module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_X_13_2_2_8  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_X_7_1_5 : (stepItems 7 lit7.layout 1 5).all
    (fastFaultOK (fi 7 .X lit7) 2) = true := by decide +kernel
