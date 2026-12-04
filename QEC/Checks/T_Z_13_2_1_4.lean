module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_13_2_1_7  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_Z_13_2_1_4 : (((secPos 13 .Z lit13.layout).drop 32).take 8).all
    (fun m => fastTypeOK (fi 13 .Z lit13) 2 m 1) = true := by decide +kernel
