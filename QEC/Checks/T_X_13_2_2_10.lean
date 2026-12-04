module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_Z_9_0_0  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_X_13_2_2_10 : (((secPos 13 .X lit13.layout).drop 80).take 8).all
    (fun m => fastTypeOK (fi 13 .X lit13) 2 m 2) = true := by decide +kernel
