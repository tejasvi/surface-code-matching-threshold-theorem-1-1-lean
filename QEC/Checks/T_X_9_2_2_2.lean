module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_13_1_0_2  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_X_9_2_2_2 : (((secPos 9 .X lit9.layout).drop 16).take 8).all
    (fun m => fastTypeOK (fi 9 .X lit9) 2 m 2) = true := by decide +kernel
