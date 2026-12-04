module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_7_1_0_2  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_X_7_1_0_2 : (((secPos 7 .X lit7.layout).drop 16).take 8).all
    (fun m => fastTypeOK (fi 7 .X lit7) 1 m 0) = true := by decide +kernel
