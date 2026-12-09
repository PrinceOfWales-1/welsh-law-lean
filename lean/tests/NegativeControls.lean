import WelshLaw
/-! Negative controls. Every `example` below states something FALSE about the model.
    Run `lake env lean tests/NegativeControls.lean`: the kernel must reject all three.
    If any of them is accepted, the model or the proof method is unsound. -/
open WelshLaw

-- s172(1)(d) of the Tax Collection and Management (Wales) Act 2016 exists: FALSE
example : ANAW_2016_6.exists_ 2311 = true := by decide +kernel

-- s187A(1)(e) of that Act is not in force: FALSE
example : ANAW_2016_6.inForce 2245 = false := by decide +kernel

-- id 0 of the Local Government (Wales) Measure 2009 has the path "nonsense": FALSE
example : MWA_2009_2.paths.lookup 0 = some "nonsense" := by decide +kernel

#print axioms WelshLaw.Faults.anaw_2016_6__s_187A_1_e__to__s_172_1_d
