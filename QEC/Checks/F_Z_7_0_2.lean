module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_Z_7_1_2  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_Z_7_0_2 : (stepItems 7 lit7.layout 0 2).all
    (fastFaultOK (fi 7 .Z lit7) 2) = true := by decide +kernel
