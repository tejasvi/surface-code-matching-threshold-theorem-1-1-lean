module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_X_7_0_6  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_X_3_3_2_0 : (((secPos 3 .X lit3.layout).drop 0).take 8).all
    (fun m => fastTypeOK (fi 3 .X lit3) 3 m 2) = true := by decide +kernel
