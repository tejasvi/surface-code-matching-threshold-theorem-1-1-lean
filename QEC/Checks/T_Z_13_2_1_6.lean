module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_X_13_3_2_2  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_Z_13_2_1_6 : (((secPos 13 .Z lit13.layout).drop 48).take 8).all
    (fun m => fastTypeOK (fi 13 .Z lit13) 2 m 1) = true := by decide +kernel
