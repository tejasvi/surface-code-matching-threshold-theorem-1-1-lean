module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_13_1_0_8  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_Z_7_2_2_1 : (((secPos 7 .Z lit7.layout).drop 8).take 8).all
    (fun m => fastTypeOK (fi 7 .Z lit7) 2 m 2) = true := by decide +kernel
