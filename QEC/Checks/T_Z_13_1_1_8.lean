module

public import QEC.Circuit.FastCheck

@[expose] public section

open QEC.Circ

set_option maxRecDepth 100000

theorem ty_Z_13_1_1_8 : (((secPos 13 .Z lit13.layout).drop 64).take 8).all
    (fun m => fastTypeOK (fi 13 .Z lit13) 1 m 1) = true := by decide +kernel
