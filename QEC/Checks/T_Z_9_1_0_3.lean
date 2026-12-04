module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_Z_13_0_0  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_Z_9_1_0_3 : (((secPos 9 .Z lit9.layout).drop 24).take 8).all
    (fun m => fastTypeOK (fi 9 .Z lit9) 1 m 0) = true := by decide +kernel
