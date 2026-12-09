/-! English and Welsh texts of Welsh Acts and Measures that disagree.

    Both language texts have equal standing (Government of Wales Act 2006, s. 156).
    Each `en_…` / `cy_…` string below is the as-enacted text of the provision, copied verbatim
    from legislation.gov.uk by `gen_bilingual.py`. Each theorem is proved by the kernel
    evaluating the parser below on those strings: no figure is entered by hand. -/
namespace WelshLaw.Bilingual

/-- Maximal runs of ASCII digits in a text, read as numbers. -/
def numerals (s : String) : List Nat :=
  let rec go : List Char → Nat → Bool → List Nat
    | [], acc, inNum => if inNum then [acc] else []
    | c :: cs, acc, inNum =>
      if c.isDigit then go cs (acc * 10 + (c.toNat - 48)) true
      else if inNum then acc :: go cs 0 false else go cs 0 false
  go s.toList 0 false

/-- `p` occurs as a contiguous substring of `s`. -/
def occurs (p s : String) : Bool :=
  let pl := p.toList
  let rec go : List Char → Bool
    | [] => pl.isEmpty
    | c :: cs => pl.isPrefixOf (c :: cs) || go cs
  go s.toList

/-- Building Safety (Wales) Act 2026, section/117/6/c (asc/2026/5), English, as enacted. -/
def en_buildingSafety_s117_6_c : String := "“the relevant time” means the beginning of 20 February 2026;"
/-- The same provision, Welsh, as enacted. -/
def cy_buildingSafety_s117_6_c : String := "ystyr “yr adeg berthnasol” yw dechrau 14 Chwefror 2022;"
/-- English date 20 February 2026; Welsh 14 Chwefror 2022. -/
theorem buildingSafety_s117_6_c :
    (numerals en_buildingSafety_s117_6_c).count 2026 ≠ (numerals cy_buildingSafety_s117_6_c).count 2026 ∧
    (numerals en_buildingSafety_s117_6_c).count 2022 ≠ (numerals cy_buildingSafety_s117_6_c).count 2022 := by
  decide +kernel

/-- Bus Services (Wales) Act 2026, section/37/2/a (asc/2026/2), English, as enacted. -/
def en_busServices_s37_2_a : String := "must also make provision for that relevant transfer to be treated as being a relevant transfer within the meaning of TUPE for the purposes of sections 257 and 258 of the Pensions Act 2004, and any regulations made under section 258 of that Act;"
/-- The same provision, Welsh, as enacted. -/
def cy_busServices_s37_2_a : String := "rhaid iddynt hefyd wneud darpariaeth i’r trosglwyddiad perthnasol hwnnw gael ei drin fel pe bai’n drosglwyddiad perthnasol, o fewn yr ystyr a roddir i “relevant transfer” yn Rheoliadau TUPE, at ddibenion adrannau 257 a 258 o Ddeddf Pensiynau 2024, ac unrhyw reoliadau a wneir o dan adran 258 o’r Ddeddf honno;"
/-- English cites the Pensions Act 2004; Welsh Deddf Pensiynau 2024. -/
theorem busServices_s37_2_a :
    (numerals en_busServices_s37_2_a).count 2004 ≠ (numerals cy_busServices_s37_2_a).count 2004 ∧
    (numerals en_busServices_s37_2_a).count 2024 ≠ (numerals cy_busServices_s37_2_a).count 2024 := by
  decide +kernel

/-- Healthy Eating in Schools (Wales) Measure 2009, section/9 (mwa/2009/3), English, as enacted. -/
def en_healthyEating_s9 : String := "Any regulations made under section 114A of the 1998 Act by the Assembly constituted by the Government of Wales Act 1998 or by the Welsh Ministers or which have effect as if made under that section by virtue of section 86(3) of the Education and Inspections Act 2006 and which have effect immediately before the commencement of this section have effect in relation to Wales after that commencement as if made by the Welsh Ministers under section 4 of this Measure."
/-- The same provision, Welsh, as enacted. -/
def cy_healthyEating_s9 : String := "Mae unrhyw reoliadau a wnaed o dan adran 114A o Ddeddf 1998 gan y Cynulliad a gyfansoddwyd gan Ddeddf Llywodraeth Cymru 1998 neu gan Weinidogion Cymru neu sy'n effeithiol fel pe baent wedi'u gwneud o dan yr adran honno yn rhinwedd adran 86(3) o Ddeddf Addysg ac Arolygiadau 2006 ac sy'n effeithiol yn union cyn i'r adran hon gychwyn yn effeithiol o ran Cymru ar ôl iddi gychwyn fel pe baent wedi'u gwneud gan Weinidogion Cymru o dan adran 7 o'r Mesur hwn."
/-- English “section 4”; Welsh “adran 7”. -/
theorem healthyEating_s9 :
    (numerals en_healthyEating_s9).count 4 ≠ (numerals cy_healthyEating_s9).count 4 ∧
    (numerals en_healthyEating_s9).count 7 ≠ (numerals cy_healthyEating_s9).count 7 := by
  decide +kernel

/-- National Assembly for Wales (Remuneration) Measure 2010, schedule/2/paragraph/6 (mwa/2010/4), English, as enacted. -/
def en_remuneration_sch2_para6 : String := "Paragraph 5 does not apply if it appears to the Assembly Commission that the person in question is disqualified from membership of the Board under section 4."
/-- The same provision, Welsh, as enacted. -/
def cy_remuneration_sch2_para6 : String := "Nid yw paragraff 3 yn gymwys os yw'n ymddangos i Gomisiwn y Cynulliad fod y person o dan sylw wedi'i anghymhwyso rhag bod yn aelod o'r Bwrdd o dan adran 3."
/-- English “Paragraph 5 … section 4”; Welsh “paragraff 3 … adran 3”. -/
theorem remuneration_sch2_para6 :
    (numerals en_remuneration_sch2_para6).count 5 ≠ (numerals cy_remuneration_sch2_para6).count 5 ∧
    (numerals en_remuneration_sch2_para6).count 3 ≠ (numerals cy_remuneration_sch2_para6).count 3 := by
  decide +kernel

/-- Additional Learning Needs and Education Tribunal (Wales) Act 2018, section/12/2/c (anaw/2018/2), English, as enacted. -/
def en_aln_s12_2_c : String := "the governing body requests a local authority in England to secure an assessment under section 36(1) of the Children and Families Act 2014 (c. 6) and, by virtue of the request or otherwise, the authority is responsible for the child or young person (within the meaning given by section 24(1) of that Act);"
/-- The same provision, Welsh, as enacted. -/
def cy_aln_s12_2_c : String := "bod y corff llywodraethu yn gofyn i awdurdod lleol yn Lloegr sicrhau asesiad o dan adran 39(1) o Ddeddf Plant a Theuluoedd 2014 (p. 6) a bod yr awdurdod, yn rhinwedd y cais neu fel arall, yn gyfrifol am y plentyn neu’r person ifanc (o fewn yr ystyr a roddir gan adran 24(1) o’r Ddeddf honno);"
/-- English s36(1) Children and Families Act 2014; Welsh adran 39(1). -/
theorem aln_s12_2_c :
    (numerals en_aln_s12_2_c).count 36 ≠ (numerals cy_aln_s12_2_c).count 36 ∧
    (numerals en_aln_s12_2_c).count 39 ≠ (numerals cy_aln_s12_2_c).count 39 := by
  decide +kernel

/-- Tertiary Education and Research (Wales) Act 2022, section/143/4/c (asc/2022/1), English, as enacted. -/
def en_tertiary_s143_4_c : String := "from Part 3, sections 88(3), 94(3) and (7)(b), 98(2), 99(6), 104(5) and 105(4);"
/-- The same provision, Welsh, as enacted. -/
def cy_tertiary_s143_4_c : String := "o Ran 3, adrannau 88(3), 94(4) a (7)(b), 98(2), 99(6), 104(5) a 105(4);"
/-- English 94(3); Welsh 94(4). -/
theorem tertiary_s143_4_c :
    (numerals en_tertiary_s143_4_c).count 3 ≠ (numerals cy_tertiary_s143_4_c).count 3 ∧
    (numerals en_tertiary_s143_4_c).count 4 ≠ (numerals cy_tertiary_s143_4_c).count 4 := by
  decide +kernel

/-- Mobile Homes (Wales) Act 2013, schedule/2/paragraph/32/4 (anaw/2013/6), English, as enacted. -/
def en_mobileHomes_sch2_para32_4 : String := "Unless the occupier has agreed otherwise, the owner may enter the pitch for a reason other than one specified in sub-paragraph (3) or (2) only if the owner has given the occupier at least 14 clear days’ written notice of the date, time and reason for the visit."
/-- The same provision, Welsh, as enacted. -/
def cy_mobileHomes_sch2_para32_4 : String := "Oni bai bod y meddiannydd wedi cytuno fel arall, caiff y perchennog fynd i’r llain am reswm heblaw’r un a bennir yn is-baragraff (1) neu (2) dim ond os yw’r perchennog wedi rhoi o leiaf 14 o ddiwrnodau clir o hysbysiad ysgrifenedig o ddyddiad ac amser yr ymweliad a’r rheswm drosto."
/-- English sub-paragraph (3) or (2); Welsh (1) neu (2). -/
theorem mobileHomes_sch2_para32_4 :
    (numerals en_mobileHomes_sch2_para32_4).count 3 ≠ (numerals cy_mobileHomes_sch2_para32_4).count 3 ∧
    (numerals en_mobileHomes_sch2_para32_4).count 1 ≠ (numerals cy_mobileHomes_sch2_para32_4).count 1 := by
  decide +kernel

/-- Local Government Finance (Wales) Act 2024, section/21 (asc/2024/6), English, as enacted. -/
def en_lgFinance_s21 : String := "In this Act— “the 1988 Act” (“Deddf 1988”) has the meaning given by section 1(1); “the 1992 Act” (“Deddf 1992”) has the meaning given by section 16(1)."
/-- The same provision, Welsh, as enacted. -/
def cy_lgFinance_s21 : String := "Yn y Ddeddf hon— mae i “Deddf 1988” (“the 1998 Act”) yr ystyr a roddir gan adran 1(1); mae i “Deddf 1992” (“the 1992 Act”) yr ystyr a roddir gan adran 16(1)."
/-- Welsh glosses the 1988 Act as “the 1998 Act”. -/
theorem lgFinance_s21 :
    (numerals en_lgFinance_s21).count 1988 ≠ (numerals cy_lgFinance_s21).count 1988 ∧
    (numerals en_lgFinance_s21).count 1998 ≠ (numerals cy_lgFinance_s21).count 1998 := by
  decide +kernel

/-- Development of Tourism and Regulation of Visitor Accommodation (Wales) Act 2026, schedule/2/paragraph/2 (asc/2026/10), English, as enacted. -/
def en_tourism_sch2_para2 : String := "In section 3 (meaning of “visitor accommodation provider”), in subsection (5)(b) after “time” insert “(and regardless of whether there is‍ a statement in the person’s entry in the register under paragraph 2A(b) of Schedule 1 that the person is not providing or offering to provide visitor accommodation)”."
/-- The same provision, Welsh, as enacted. -/
def cy_tourism_sch2_para2 : String := "Yn adran 3 (ystyr “darparwr llety ymwelwyr”), yn is-adran (5)(b) ar ôl “benodol” mewnosoder “(ac ni waeth a‍ oes datganiad yng nghofnod y person yn y gofrestr nad yw’r person yn darparu, neu’n cynnig darparu, llety ymwelwyr)”."
/-- Welsh omits “under paragraph 2A(b) of Schedule 1”. -/
theorem tourism_sch2_para2 :
    occurs "paragraph 2A(b) of Schedule 1" en_tourism_sch2_para2 = true ∧ occurs "2A" cy_tourism_sch2_para2 = false := by
  decide +kernel

/-- Housing (Wales) Act 2014, section/28/4/a (anaw/2014/7), English, as enacted. -/
def en_housing_s28_4_a : String := "any other power of the person designated under section 3 to bring legal proceedings;"
/-- The same provision, Welsh, as enacted. -/
def cy_housing_s28_4_a : String := "unrhyw un neu ragor o bwerau eraill y person a ddynodir o dan adran 3(1) i ddwyn achos troseddol;"
/-- English “legal proceedings”; Welsh “achos troseddol” (criminal proceedings). -/
theorem housing_s28_4_a :
    occurs "legal proceedings" en_housing_s28_4_a = true ∧ occurs "criminal" en_housing_s28_4_a = false ∧
    occurs "troseddol" cy_housing_s28_4_a = true := by
  decide +kernel

end WelshLaw.Bilingual
