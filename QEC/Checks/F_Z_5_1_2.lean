module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_13_1_0_0  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_Z_5_1_2 : (stepItems 5 lit5.layout 1 2).all
    (fastFaultOK (fi 5 .Z lit5) 2) = true := by decide +kernel
