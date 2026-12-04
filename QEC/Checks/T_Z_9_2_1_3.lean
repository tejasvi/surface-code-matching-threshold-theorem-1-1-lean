module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_X_9_1_5  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_Z_9_2_1_3 : (((secPos 9 .Z lit9.layout).drop 24).take 8).all
    (fun m => fastTypeOK (fi 9 .Z lit9) 2 m 1) = true := by decide +kernel
