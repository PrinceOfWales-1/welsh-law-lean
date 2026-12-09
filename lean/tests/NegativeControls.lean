import WelshLaw
import WelshLaw.VisitorLevy.PenaltyPoints
/-! Negative controls. Every `example` below states something FALSE about the model.
    Run `lake env lean tests/NegativeControls.lean`: the kernel must reject every `example`.
    If any of them is accepted, the model or the proof method is unsound. -/
open WelshLaw

-- s172(1)(d) of the Tax Collection and Management (Wales) Act 2016 exists: FALSE
example : ANAW_2016_6.exists_ 2311 = true := by decide +kernel

-- s187A(1)(e) of that Act is not in force: FALSE
example : ANAW_2016_6.inForce 2245 = false := by decide +kernel

-- id 0 of the Local Government (Wales) Measure 2009 has the path "nonsense": FALSE
example : MWA_2009_2.paths.lookup 0 = some "nonsense" := by decide +kernel

-- The Welsh text of s117(6)(c) of the Building Safety (Wales) Act 2026 contains 2026: FALSE
example : (Bilingual.numerals Bilingual.cy_buildingSafety_s117_6_c).contains 2026 = true := by decide +kernel

-- A landlord's break clause in an ordinary two-year contract starting 1 March 2025 can end it early: FALSE
example : RentingHomes.usableEarliest .ordinary ⟨2025, 3, 1⟩ 24 = true := by decide +kernel

-- No occupation date in 2023–2030 lets it work: FALSE (30 and 31 August do)
example : RentingHomes.occDates.filter (fun o => RentingHomes.usableEarliest .ordinary o 24) = [] := by decide +kernel

-- The late-filing hotel is moved to quarterly returns at some point: FALSE
example : WelshLaw.VisitorLevy.frequencies (WelshLaw.VisitorLevy.altPoints 2027 11) 2027 20 20000 = List.replicate 20 false := by decide +kernel

-- A hotel late every year (not alternate years) never holds two points: FALSE
example : (WelshLaw.RentingHomes.datesOfYears 2027 4).all (fun d => WelshLaw.VisitorLevy.pointsHeld
    ((List.range 3).map (fun i => (⟨WelshLaw.VisitorLevy.filingDate (2027 + i), ⟨2027 + i, 6, 1⟩⟩ : WelshLaw.VisitorLevy.Point))) d ≤ 1) = true := by decide +kernel

#print axioms WelshLaw.Faults.anaw_2016_6__s_187A_1_e__to__s_172_1_d
#print axioms WelshLaw.RentingHomes.twoYear_ordinary_any_notice
#print axioms WelshLaw.RentingHomes.twoYear_ordinary_century
#print axioms WelshLaw.Bilingual.buildingSafety_s117_6_c
#print axioms WelshLaw.VisitorLevy.one_point_locks_two_years
#print axioms WelshLaw.VisitorLevy.alternate_points_never_overlap
