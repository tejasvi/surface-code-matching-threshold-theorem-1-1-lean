module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_X_5_0_5  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_Z_13_3_2_10 : (((secPos 13 .Z lit13.layout).drop 80).take 8).all
    (fun m => fastTypeOK (fi 13 .Z lit13) 3 m 2) = true := by decide +kernel
