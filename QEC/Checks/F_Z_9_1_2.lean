module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_13_3_2_6  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_Z_9_1_2 : (stepItems 9 lit9.layout 1 2).all
    (fastFaultOK (fi 9 .Z lit9) 2) = true := by decide +kernel
