module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_X_3_1_0_0  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_Z_3_1_0_0 : (((secPos 3 .Z lit3.layout).drop 0).take 8).all
    (fun m => fastTypeOK (fi 3 .Z lit3) 1 m 0) = true := by decide +kernel
