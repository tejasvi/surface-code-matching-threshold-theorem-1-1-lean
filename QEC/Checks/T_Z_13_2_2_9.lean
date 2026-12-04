module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_X_7_1_0_1  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_Z_13_2_2_9 : (((secPos 13 .Z lit13.layout).drop 72).take 8).all
    (fun m => fastTypeOK (fi 13 .Z lit13) 2 m 2) = true := by decide +kernel
