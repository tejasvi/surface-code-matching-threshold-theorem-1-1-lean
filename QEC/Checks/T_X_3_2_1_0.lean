module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_Z_5_0_4  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_X_3_2_1_0 : (((secPos 3 .X lit3.layout).drop 0).take 8).all
    (fun m => fastTypeOK (fi 3 .X lit3) 2 m 1) = true := by decide +kernel
