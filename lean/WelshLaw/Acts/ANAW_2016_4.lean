import WelshLaw.Basic
set_option maxRecDepth 200000
set_option maxHeartbeats 0
/-! Historic Environment (Wales) Act 2016 (repealed) (anaw/2016/4), as published on legislation.gov.uk (revised, 2024-11-04). 66 provisions. -/
namespace WelshLaw.ANAW_2016_4
open WelshLaw

/-- Printed path of every provision (and of every unresolved reference target), by id. -/
def paths : List (Nat × String) := [
  (0, "part/1"),
  (1, "section/1"),
  (2, "part/2"),
  (3, "part/2/crossheading/overview"),
  (4, "section/2"),
  (5, "part/2/crossheading/schedule-of-monuments"),
  (6, "section/3"),
  (7, "section/4"),
  (8, "part/2/crossheading/scheduled-monument-consent"),
  (9, "section/5"),
  (10, "section/6"),
  (11, "section/7"),
  (12, "section/8"),
  (13, "section/9"),
  (14, "section/10"),
  (15, "part/2/crossheading/agreements-relating-to-scheduled-monuments"),
  (16, "section/11"),
  (17, "part/2/crossheading/scheduled-monuments-enforcement"),
  (18, "section/12"),
  (19, "section/13"),
  (20, "section/14"),
  (21, "part/2/crossheading/modifications-relating-to-offences"),
  (22, "section/15"),
  (23, "section/16"),
  (24, "section/17"),
  (25, "part/2/crossheading/historic-parks-and-gardens"),
  (26, "section/18"),
  (27, "part/2/crossheading/miscellaneous"),
  (28, "section/19"),
  (29, "section/20"),
  (30, "section/21"),
  (31, "section/22"),
  (32, "part/3"),
  (33, "part/3/crossheading/overview"),
  (34, "section/23"),
  (35, "part/3/crossheading/listing-of-buildings-of-special-architectural-or-historic-interest"),
  (36, "section/24"),
  (37, "section/25"),
  (38, "section/26"),
  (39, "section/27"),
  (40, "part/3/crossheading/agreements-relating-to-listed-buildings"),
  (41, "section/28"),
  (42, "part/3/crossheading/listed-buildings-enforcement"),
  (43, "section/29"),
  (44, "part/3/crossheading/prevention-of-deterioration-or-damage-to-listed-buildings"),
  (45, "section/30"),
  (46, "section/31"),
  (47, "part/3/crossheading/miscellaneous"),
  (48, "section/32"),
  (49, "section/33"),
  (50, "part/4"),
  (51, "part/4/crossheading/historic-place-names"),
  (52, "section/34"),
  (53, "part/4/crossheading/historic-environment-records"),
  (54, "section/35"),
  (55, "section/36"),
  (56, "section/37"),
  (57, "part/4/crossheading/advisory-panel-for-the-welsh-historic-environment"),
  (58, "section/38"),
  (59, "section/39"),
  (60, "part/5"),
  (61, "section/40"),
  (62, "section/41"),
  (63, "section/42"),
  (64, "schedule/1"),
  (65, "schedule/2")
]

def provisions : List (Nat × Status) := [
  (0, .repealed),
  (1, .repealed),
  (2, .repealed),
  (3, .repealed),
  (4, .repealed),
  (5, .repealed),
  (6, .repealed),
  (7, .repealed),
  (8, .repealed),
  (9, .repealed),
  (10, .repealed),
  (11, .repealed),
  (12, .repealed),
  (13, .repealed),
  (14, .repealed),
  (15, .repealed),
  (16, .repealed),
  (17, .repealed),
  (18, .repealed),
  (19, .repealed),
  (20, .repealed),
  (21, .repealed),
  (22, .repealed),
  (23, .repealed),
  (24, .repealed),
  (25, .repealed),
  (26, .repealed),
  (27, .repealed),
  (28, .repealed),
  (29, .repealed),
  (30, .repealed),
  (31, .repealed),
  (32, .repealed),
  (33, .repealed),
  (34, .repealed),
  (35, .repealed),
  (36, .repealed),
  (37, .repealed),
  (38, .repealed),
  (39, .repealed),
  (40, .repealed),
  (41, .repealed),
  (42, .repealed),
  (43, .repealed),
  (44, .repealed),
  (45, .repealed),
  (46, .repealed),
  (47, .repealed),
  (48, .repealed),
  (49, .repealed),
  (50, .repealed),
  (51, .repealed),
  (52, .repealed),
  (53, .repealed),
  (54, .repealed),
  (55, .repealed),
  (56, .repealed),
  (57, .repealed),
  (58, .repealed),
  (59, .repealed),
  (60, .repealed),
  (61, .repealed),
  (62, .repealed),
  (63, .repealed),
  (64, .repealed),
  (65, .repealed)
]

def mask : Nat := maskOf isInForce provisions
def existsMask : Nat := maskOf (fun _ => true) provisions
def inForce (i : Nat) : Bool := member mask i
def exists_ (i : Nat) : Bool := member existsMask i

/-- Targets of references (from any Welsh Act or Measure) that resolve to an in-force provision. -/
def refsInForce : List Nat := []
def refsProspective : List Nat := []

theorem refs_in_force : refsInForce.all inForce = true := by decide +kernel
theorem refs_prospective : refsProspective.all exists_ = true := by decide +kernel

/-- Printed numbers of in-force siblings, coded as Nats. -/
def siblingNumbers : List (List Nat) := []
theorem numbering_ok : siblingNumbers.all (fun g => decide g.Nodup) = true := by decide +kernel

end WelshLaw.ANAW_2016_4
