module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_Z_3_0_3  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem fl_Z_3_0_4 : (stepItems 3 lit3.layout 0 4).all
    (fastFaultOK (fi 3 .Z lit3) 2) = true := by decide +kernel
