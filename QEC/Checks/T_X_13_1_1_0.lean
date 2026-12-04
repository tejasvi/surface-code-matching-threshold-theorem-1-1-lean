module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_X_9_1_1_4  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_X_13_1_1_0 : (((secPos 13 .X lit13.layout).drop 0).take 8).all
    (fun m => fastTypeOK (fi 13 .X lit13) 1 m 1) = true := by decide +kernel
