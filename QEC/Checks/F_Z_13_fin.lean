module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_X_13_fin  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem flfin_Z_13 : (finItems 13 lit13.layout).all
    (fastFaultOK (fi 13 .Z lit13) 2) = true := by decide +kernel
