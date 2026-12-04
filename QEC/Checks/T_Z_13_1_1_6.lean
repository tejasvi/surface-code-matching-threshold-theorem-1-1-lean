module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_X_13_1_1_4  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_Z_13_1_1_6 : (((secPos 13 .Z lit13.layout).drop 48).take 8).all
    (fun m => fastTypeOK (fi 13 .Z lit13) 1 m 1) = true := by decide +kernel
