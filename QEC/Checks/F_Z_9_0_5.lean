module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_Z_9_1_5  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_Z_9_0_5 : (stepItems 9 lit9.layout 0 5).all
    (fastFaultOK (fi 9 .Z lit9) 2) = true := by decide +kernel
