module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_3_2_1_0  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_Z_5_1_5 : (stepItems 5 lit5.layout 1 5).all
    (fastFaultOK (fi 5 .Z lit5) 2) = true := by decide +kernel
