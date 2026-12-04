module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_X_7_0_7  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_X_5_1_0_1 : (((secPos 5 .X lit5.layout).drop 8).take 8).all
    (fun m => fastTypeOK (fi 5 .X lit5) 1 m 0) = true := by decide +kernel
