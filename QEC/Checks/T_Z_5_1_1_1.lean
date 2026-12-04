module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_X_3_2_2_0  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_Z_5_1_1_1 : (((secPos 5 .Z lit5.layout).drop 8).take 8).all
    (fun m => fastTypeOK (fi 5 .Z lit5) 1 m 1) = true := by decide +kernel
