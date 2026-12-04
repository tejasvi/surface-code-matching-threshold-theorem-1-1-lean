module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_7_2_1_2  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_Z_7_3_2_2 : (((secPos 7 .Z lit7.layout).drop 16).take 8).all
    (fun m => fastTypeOK (fi 7 .Z lit7) 3 m 2) = true := by decide +kernel
