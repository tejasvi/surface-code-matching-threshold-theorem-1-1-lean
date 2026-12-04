module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_7_3_2_1  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_X_9_2_1_2 : (((secPos 9 .X lit9.layout).drop 16).take 8).all
    (fun m => fastTypeOK (fi 9 .X lit9) 2 m 1) = true := by decide +kernel
