module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_X_9_1_0_1  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_Z_5_1_1_0 : (((secPos 5 .Z lit5.layout).drop 0).take 8).all
    (fun m => fastTypeOK (fi 5 .Z lit5) 1 m 1) = true := by decide +kernel
