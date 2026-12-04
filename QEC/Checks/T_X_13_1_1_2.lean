module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_13_1_1_6  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_X_13_1_1_2 : (((secPos 13 .X lit13.layout).drop 16).take 8).all
    (fun m => fastTypeOK (fi 13 .X lit13) 1 m 1) = true := by decide +kernel
