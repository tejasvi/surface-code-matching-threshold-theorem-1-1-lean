module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_Z_9_fin  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem flfin_Z_7 : (finItems 7 lit7.layout).all
    (fastFaultOK (fi 7 .Z lit7) 2) = true := by decide +kernel
