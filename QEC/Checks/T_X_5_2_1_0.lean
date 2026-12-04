module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_X_5_3_2_0  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_X_5_2_1_0 : (((secPos 5 .X lit5.layout).drop 0).take 8).all
    (fun m => fastTypeOK (fi 5 .X lit5) 2 m 1) = true := by decide +kernel
