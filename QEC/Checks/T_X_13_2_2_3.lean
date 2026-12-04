module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_X_13_1_1_6  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_X_13_2_2_3 : (((secPos 13 .X lit13.layout).drop 24).take 8).all
    (fun m => fastTypeOK (fi 13 .X lit13) 2 m 2) = true := by decide +kernel
