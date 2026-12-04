module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_7_1_0_0  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_Z_9_2_2_4 : (((secPos 9 .Z lit9.layout).drop 32).take 8).all
    (fun m => fastTypeOK (fi 9 .Z lit9) 2 m 2) = true := by decide +kernel
