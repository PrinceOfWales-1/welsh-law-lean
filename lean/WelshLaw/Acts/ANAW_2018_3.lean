import WelshLaw.Basic
set_option maxRecDepth 200000
set_option maxHeartbeats 0
/-! Law Derived from the European Union (Wales) Act 2018 (repealed) (anaw/2018/3), as published on legislation.gov.uk (revised, 2018-11-22). 51 provisions. -/
namespace WelshLaw.ANAW_2018_3
open WelshLaw

/-- Printed path of every provision (and of every unresolved reference target), by id. -/
def paths : List (Nat × String) := [
  (0, "crossheading/introduction"),
  (1, "section/1"),
  (2, "crossheading/eu-derived-welsh-law"),
  (3, "section/2"),
  (4, "section/3"),
  (5, "section/4"),
  (6, "section/5"),
  (7, "section/6"),
  (8, "section/7"),
  (9, "section/8"),
  (10, "crossheading/further-powers-of-the-welsh-ministers-in-connection-with-withdrawal-from-the-eu"),
  (11, "section/9"),
  (12, "section/10"),
  (13, "section/11"),
  (14, "section/12"),
  (15, "section/13"),
  (16, "crossheading/welsh-ministers-consent-to-subordinate-legislation-within-the-scope-of-eu-law"),
  (17, "section/14"),
  (18, "section/15"),
  (19, "section/16"),
  (20, "crossheading/devolved-competence"),
  (21, "section/17"),
  (22, "crossheading/general"),
  (23, "section/18"),
  (24, "section/19"),
  (25, "section/20"),
  (26, "section/21"),
  (27, "section/22"),
  (28, "section/23"),
  (29, "schedule/1"),
  (30, "schedule/1/crossheading/power-to-provide-for-fees-or-charges-new-functions"),
  (31, "schedule/1/paragraph/1"),
  (32, "schedule/1/crossheading/power-to-modify-preexit-fees-or-charges"),
  (33, "schedule/1/paragraph/2"),
  (34, "schedule/1/crossheading/restriction-on-exercise-of-power-under-paragraph-2"),
  (35, "schedule/1/paragraph/3"),
  (36, "schedule/1/crossheading/relationship-to-other-powers"),
  (37, "schedule/1/paragraph/4"),
  (38, "schedule/2"),
  (39, "schedule/2/crossheading/enhanced-procedure-regulations"),
  (40, "schedule/2/paragraph/1"),
  (41, "schedule/2/crossheading/disclosure-of-representations"),
  (42, "schedule/2/paragraph/2"),
  (43, "schedule/2/crossheading/standard-procedure-regulations"),
  (44, "schedule/2/paragraph/3"),
  (45, "schedule/2/crossheading/urgent-procedure-regulations"),
  (46, "schedule/2/paragraph/4"),
  (47, "schedule/2/crossheading/procedure-on-reexercise-of-certain-powers"),
  (48, "schedule/2/paragraph/5"),
  (49, "schedule/2/crossheading/combinations-of-instruments"),
  (50, "schedule/2/paragraph/6")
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
  (50, .repealed)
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

end WelshLaw.ANAW_2018_3
