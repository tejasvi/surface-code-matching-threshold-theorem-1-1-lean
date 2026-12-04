module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_9_1_0_2  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_X_13_1_0_9 : (((secPos 13 .X lit13.layout).drop 72).take 8).all
    (fun m => fastTypeOK (fi 13 .X lit13) 1 m 0) = true := by decide +kernel
