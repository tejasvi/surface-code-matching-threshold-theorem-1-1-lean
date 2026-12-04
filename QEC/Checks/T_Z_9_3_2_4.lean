module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_9_2_1_4  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_Z_9_3_2_4 : (((secPos 9 .Z lit9.layout).drop 32).take 8).all
    (fun m => fastTypeOK (fi 9 .Z lit9) 3 m 2) = true := by decide +kernel
