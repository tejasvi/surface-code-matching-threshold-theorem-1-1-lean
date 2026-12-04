module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_13_1_1_0  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_Z_9_1_1_4 : (((secPos 9 .Z lit9.layout).drop 32).take 8).all
    (fun m => fastTypeOK (fi 9 .Z lit9) 1 m 1) = true := by decide +kernel
