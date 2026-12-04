module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_13_1_0_10  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_Z_5_2_2_1 : (((secPos 5 .Z lit5.layout).drop 8).take 8).all
    (fun m => fastTypeOK (fi 5 .Z lit5) 2 m 2) = true := by decide +kernel
