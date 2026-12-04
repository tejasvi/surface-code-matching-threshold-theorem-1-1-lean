module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_X_13_2_1_8  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_X_13_3_2_8 : (((secPos 13 .X lit13.layout).drop 64).take 8).all
    (fun m => fastTypeOK (fi 13 .X lit13) 3 m 2) = true := by decide +kernel
