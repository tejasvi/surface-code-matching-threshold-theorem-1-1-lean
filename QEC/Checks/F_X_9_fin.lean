module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_Z_3_0_0  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem flfin_X_9 : (finItems 9 lit9.layout).all
    (fastFaultOK (fi 9 .X lit9) 2) = true := by decide +kernel
