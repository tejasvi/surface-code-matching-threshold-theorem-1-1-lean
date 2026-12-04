module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_X_9_0_1  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_X_9_1_0_2 : (((secPos 9 .X lit9.layout).drop 16).take 8).all
    (fun m => fastTypeOK (fi 9 .X lit9) 1 m 0) = true := by decide +kernel
