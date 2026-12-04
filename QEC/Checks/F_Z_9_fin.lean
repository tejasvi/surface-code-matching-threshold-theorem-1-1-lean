module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_X_9_fin  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem flfin_Z_9 : (finItems 9 lit9.layout).all
    (fastFaultOK (fi 9 .Z lit9) 2) = true := by decide +kernel
