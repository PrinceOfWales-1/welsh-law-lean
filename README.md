# Welsh primary legislation in Lean 4

A formal model of the structure of all 100 Acts and Measures of the Senedd (as at 9 December 2026),
with machine-checked proofs of:

* 9,410 cross-reference targets that resolve, and 11 reference faults (`lean/WelshLaw/Faults.lean`);
* 10 contradictions between the English and Welsh texts, proved from the enacted text of both (`lean/WelshLaw/Bilingual.lean`);
* a rule-level result for the Renting Homes (Wales) Act 2016: the landlord's break clause that s194(1A)(a)
  permits in a two-year contract cannot end an ordinary contract before its term ends, except for tenancies
  beginning on 30 or 31 August (`lean/WelshLaw/RentingHomes/`).
The accompanying paper, *Dangling references in the statute law of Wales: a machine-checked audit of the Acts and Measures of the Senedd* (O. J. Dutfield, December 2026), is available from the author.

## Check the proofs

1. Install Lean via elan: https://lean-lang.org/install/ (the toolchain, 4.36.0, is pinned in `lean/lean-toolchain`).
2. `cd lean && lake build` - checks all 346 theorems (about three minutes).
3. `lake env lean tests/NegativeControls.lean` - six false claims, all of which the kernel must reject.

The eleven faults are collected, with readable names, in `lean/WelshLaw/Faults.lean`.

## Rebuild from source

Python 3 with lxml.

1. `python dl.py` - downloads revised and as-enacted CLML (English and Welsh) from legislation.gov.uk into `data/`.
2. `python parse.py` and `python parse.py enacted model_enacted.json` - build the provision models.
3. `python refs.py` - extracts and resolves internal cross-references (`data/refs.json`).
4. `python checks.py`, `python defcheck.py` - mechanical checks (`data/candidates.json`, `data/defcheck.json`).
5. `python gen_bilingual.py` - writes `lean/WelshLaw/Bilingual.lean` from the as-enacted texts.
6. `python gen_lean.py` - writes the Lean project from the models, `data/refs.json` and the reviewed faults in `data/verdicts.json`.

`history.py` and `ctx.py` print a provision's amendment notes and context; `dumpbad.py` lists unresolved references.

Source data: legislation.gov.uk, Crown copyright, Open Government Licence v3.0.

## The eleven proved faults

| # | Instrument | Citing provision | Cites | Target |
|---|---|---|---|---|
| 1 | Tax Collection and Management (Wales) Act 2016 | s187A(1)(e) | s172(1)(d) | never existed |
| 2 | Tax Collection and Management (Wales) Act 2016 | s187A(1)(e) | s172(1)(e) | never existed |
| 3 | Visitor Accommodation (Register and Levy) Etc. (Wales) Act 2025 | Sch 1 para 4(2) | “sub-paragraph (b)” | never existed |
| 4 | Local Government (Wales) Measure 2009 | s19(1)(d) | s33 | repealed 2021 |
| 5 | Local Government (Wales) Measure 2009 | s25(5)(c) | s23(7) | repealed 2021 |
| 6 | Education (Wales) Measure 2011 | s32(3) | s30 | repealed 2013 |
| 7 | Democracy and Boundary Commission Cymru etc. Act 2013 | s2(3) | s2(2) | repealed 2024 |
| 8 | Tax Collection and Management (Wales) Act 2016 | s193 (index) | s159(2) | repealed 2018 |
| 9 | Local Government and Elections (Wales) Act 2021 | s1(d) (overview) | s18 | repealed 2026 |
| 10 | Abolition of the Right to Buy and Associated Rights (Wales) Act 2018 | s1(2) (overview) | s3 | repealed 2019 |
| 11 | Abolition of the Right to Buy and Associated Rights (Wales) Act 2018 | s1(3) (overview) | s5 | repealed 2019 |

## The Renting Homes model

`lean/WelshLaw/RentingHomes/Calendar.lean` implements calendar-month arithmetic (corresponding date rule)
and proves, for all dates, that adding months preserves date order. `BreakClause.lean` encodes ss194-196
and 201 and the contract categories of Schedules 8A, 9 and 9C; `Periodic.lean` encodes ss173-175.
`rha_dump.py` prints the provisions that were read (`data/rha_part9.txt`, `data/rha_schedules.txt`).

## What the proofs establish

The theorems are about the model, which is generated from legislation.gov.uk XML by the (unverified) Python scripts here. Each of the eleven faults was additionally checked by hand against the official print and its amendment history. Data is current to 9 December 2026.

## Licence

Code: MIT (see `LICENSE`). Legislative text and data derived from legislation.gov.uk: Crown copyright, Open Government Licence v3.0.
