module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_X_3_fin  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem flfin_Z_3 : (finItems 3 lit3.layout).all
    (fastFaultOK (fi 3 .Z lit3) 2) = true := by decide +kernel
