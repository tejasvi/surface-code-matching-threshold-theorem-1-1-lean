module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_X_9_1_7  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_X_5_3_2_1 : (((secPos 5 .X lit5.layout).drop 8).take 8).all
    (fun m => fastTypeOK (fi 5 .X lit5) 3 m 2) = true := by decide +kernel
