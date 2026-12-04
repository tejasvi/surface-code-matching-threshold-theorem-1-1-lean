module

public import QEC.Circuit.FastCheck
import QEC.Checks.F_Z_13_0_7  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_Z_7_2_1_2 : (((secPos 7 .Z lit7.layout).drop 16).take 8).all
    (fun m => fastTypeOK (fi 7 .Z lit7) 2 m 1) = true := by decide +kernel
