module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_5_2_1_1  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_Z_7_0_1 : (stepItems 7 lit7.layout 0 1).all
    (fastFaultOK (fi 7 .Z lit7) 2) = true := by decide +kernel
