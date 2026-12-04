module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_9_1_0_4  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_X_13_3_2_10 : (((secPos 13 .X lit13.layout).drop 80).take 8).all
    (fun m => fastTypeOK (fi 13 .X lit13) 3 m 2) = true := by decide +kernel
