module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_X_9_3_2_4  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_X_9_3_2_0 : (((secPos 9 .X lit9.layout).drop 0).take 8).all
    (fun m => fastTypeOK (fi 9 .X lit9) 3 m 2) = true := by decide +kernel
