import WelshLaw.Acts.ANAW_2013_4
import WelshLaw.Acts.ANAW_2016_6
import WelshLaw.Acts.ANAW_2018_1
import WelshLaw.Acts.ASC_2021_1
import WelshLaw.Acts.ASC_2025_5
import WelshLaw.Acts.MWA_2009_2
import WelshLaw.Acts.MWA_2011_7

/-! The eleven reference faults, collected. Each theorem states that an in-force provision
    of a Welsh Act or Measure refers to a provision of the same instrument that is not in force
    (it was repealed, or it never existed). -/
namespace WelshLaw.Faults
open WelshLaw

/-- anaw/2013/4 section/2/3 cites section/2/2, which is repealed. -/
theorem anaw_2013_4__s_2_3__to__s_2_2 :
    ANAW_2013_4.paths.lookup 30 = some "section/2/3" ∧ ANAW_2013_4.inForce 30 = true ∧
    ANAW_2013_4.paths.lookup 29 = some "section/2/2" ∧ ANAW_2013_4.inForce 29 = false ∧
    ANAW_2013_4.provisions.lookup 29 = some .repealed :=
  ANAW_2013_4.fault_0

/-- anaw/2016/6 section/187A/1/e cites section/172/1/d, which is absent. -/
theorem anaw_2016_6__s_187A_1_e__to__s_172_1_d :
    ANAW_2016_6.paths.lookup 2245 = some "section/187A/1/e" ∧ ANAW_2016_6.inForce 2245 = true ∧
    ANAW_2016_6.paths.lookup 2311 = some "section/172/1/d" ∧ ANAW_2016_6.inForce 2311 = false ∧
    ANAW_2016_6.exists_ 2311 = false :=
  ANAW_2016_6.fault_0

/-- anaw/2016/6 section/187A/1/e cites section/172/1/e, which is absent. -/
theorem anaw_2016_6__s_187A_1_e__to__s_172_1_e :
    ANAW_2016_6.paths.lookup 2245 = some "section/187A/1/e" ∧ ANAW_2016_6.inForce 2245 = true ∧
    ANAW_2016_6.paths.lookup 2312 = some "section/172/1/e" ∧ ANAW_2016_6.inForce 2312 = false ∧
    ANAW_2016_6.exists_ 2312 = false :=
  ANAW_2016_6.fault_1

/-- anaw/2016/6 section/193 cites section/159/2, which is absent. -/
theorem anaw_2016_6__s_193__to__s_159_2 :
    ANAW_2016_6.paths.lookup 2302 = some "section/193" ∧ ANAW_2016_6.inForce 2302 = true ∧
    ANAW_2016_6.paths.lookup 2313 = some "section/159/2" ∧ ANAW_2016_6.inForce 2313 = false ∧
    ANAW_2016_6.exists_ 2313 = false :=
  ANAW_2016_6.fault_2

/-- anaw/2018/1 section/1/2 cites section/3, which is repealed. -/
theorem anaw_2018_1__s_1_2__to__s_3 :
    ANAW_2018_1.paths.lookup 2 = some "section/1/2" ∧ ANAW_2018_1.inForce 2 = true ∧
    ANAW_2018_1.paths.lookup 15 = some "section/3" ∧ ANAW_2018_1.inForce 15 = false ∧
    ANAW_2018_1.provisions.lookup 15 = some .repealed :=
  ANAW_2018_1.fault_0

/-- anaw/2018/1 section/1/3 cites section/5, which is repealed. -/
theorem anaw_2018_1__s_1_3__to__s_5 :
    ANAW_2018_1.paths.lookup 3 = some "section/1/3" ∧ ANAW_2018_1.inForce 3 = true ∧
    ANAW_2018_1.paths.lookup 17 = some "section/5" ∧ ANAW_2018_1.inForce 17 = false ∧
    ANAW_2018_1.provisions.lookup 17 = some .repealed :=
  ANAW_2018_1.fault_1

/-- asc/2021/1 section/1/d cites section/18, which is repealed. -/
theorem asc_2021_1__s_1_d__to__s_18 :
    ASC_2021_1.paths.lookup 6 = some "section/1/d" ∧ ASC_2021_1.inForce 6 = true ∧
    ASC_2021_1.paths.lookup 159 = some "section/18" ∧ ASC_2021_1.inForce 159 = false ∧
    ASC_2021_1.provisions.lookup 159 = some .repealed :=
  ASC_2021_1.fault_0

/-- asc/2025/5 schedule/1/paragraph/4/2 cites schedule/1/paragraph/4/b, which is absent. -/
theorem asc_2025_5__sch_1_para_4_2__to__sch_1_para_4_b :
    ASC_2025_5.paths.lookup 815 = some "schedule/1/paragraph/4/2" ∧ ASC_2025_5.inForce 815 = true ∧
    ASC_2025_5.paths.lookup 965 = some "schedule/1/paragraph/4/b" ∧ ASC_2025_5.inForce 965 = false ∧
    ASC_2025_5.exists_ 965 = false :=
  ASC_2025_5.fault_0

/-- mwa/2009/2 section/19/1/d cites section/33, which is repealed. -/
theorem mwa_2009_2__s_19_1_d__to__s_33 :
    MWA_2009_2.paths.lookup 215 = some "section/19/1/d" ∧ MWA_2009_2.inForce 215 = true ∧
    MWA_2009_2.paths.lookup 437 = some "section/33" ∧ MWA_2009_2.inForce 437 = false ∧
    MWA_2009_2.provisions.lookup 437 = some .repealed :=
  MWA_2009_2.fault_0

/-- mwa/2009/2 section/25/5/c cites section/23/7, which is absent. -/
theorem mwa_2009_2__s_25_5_c__to__s_23_7 :
    MWA_2009_2.paths.lookup 310 = some "section/25/5/c" ∧ MWA_2009_2.inForce 310 = true ∧
    MWA_2009_2.paths.lookup 594 = some "section/23/7" ∧ MWA_2009_2.inForce 594 = false ∧
    MWA_2009_2.exists_ 594 = false :=
  MWA_2009_2.fault_1

/-- mwa/2011/7 section/32/3 cites section/30, which is repealed. -/
theorem mwa_2011_7__s_32_3__to__s_30 :
    MWA_2011_7.paths.lookup 241 = some "section/32/3" ∧ MWA_2011_7.inForce 241 = true ∧
    MWA_2011_7.paths.lookup 229 = some "section/30" ∧ MWA_2011_7.inForce 229 = false ∧
    MWA_2011_7.provisions.lookup 229 = some .repealed :=
  MWA_2011_7.fault_0


end WelshLaw.Faults
