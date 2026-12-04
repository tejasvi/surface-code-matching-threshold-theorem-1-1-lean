module

public import QEC.Circuit.FastCheck
import QEC.Checks.T_Z_3_1_1_0  -- build order only

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_Z_3_2_2_0 : (((secPos 3 .Z lit3.layout).drop 0).take 8).all
    (fun m => fastTypeOK (fi 3 .Z lit3) 2 m 2) = true := by decide +kernel
