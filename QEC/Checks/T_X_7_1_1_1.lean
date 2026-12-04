module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_X_13_2_2_0  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_X_7_1_1_1 : (((secPos 7 .X lit7.layout).drop 8).take 8).all
    (fun m => fastTypeOK (fi 7 .X lit7) 1 m 1) = true := by decide +kernel
