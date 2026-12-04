module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_Z_13_0_1  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_X_13_2_1_4 : (((secPos 13 .X lit13.layout).drop 32).take 8).all
    (fun m => fastTypeOK (fi 13 .X lit13) 2 m 1) = true := by decide +kernel
