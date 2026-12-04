module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_13_2_1_9  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_X_7_2_1_2 : (((secPos 7 .X lit7.layout).drop 16).take 8).all
    (fun m => fastTypeOK (fi 7 .X lit7) 2 m 1) = true := by decide +kernel
