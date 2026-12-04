module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_13_2_2_9  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_X_5_2_2_0 : (((secPos 5 .X lit5.layout).drop 0).take 8).all
    (fun m => fastTypeOK (fi 5 .X lit5) 2 m 2) = true := by decide +kernel
