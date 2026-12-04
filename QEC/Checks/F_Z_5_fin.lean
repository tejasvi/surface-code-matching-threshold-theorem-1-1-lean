module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_X_7_fin  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem flfin_Z_5 : (finItems 5 lit5.layout).all
    (fastFaultOK (fi 5 .Z lit5) 2) = true := by decide +kernel
