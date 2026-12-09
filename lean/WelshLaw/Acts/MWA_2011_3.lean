import WelshLaw.Basic
set_option maxRecDepth 200000
set_option maxHeartbeats 0
/-! Domestic Fire Safety (Wales) Measure 2011 (repealed) (mwa/2011/3), as published on legislation.gov.uk (revised, 2025-09-10). 35 provisions. -/
namespace WelshLaw.MWA_2011_3
open WelshLaw

/-- Printed path of every provision (and of every unresolved reference target), by id. -/
def paths : List (Nat × String) := [
  (0, "section/1"),
  (1, "section/2"),
  (2, "section/3"),
  (3, "section/4"),
  (4, "section/5"),
  (5, "section/6"),
  (6, "section/7"),
  (7, "section/8"),
  (8, "section/9"),
  (9, "schedule/1"),
  (10, "schedule/1/crossheading/penalty-for-contravening-section-11"),
  (11, "schedule/1/paragraph/1"),
  (12, "schedule/1/crossheading/time-limit-for-prosecution"),
  (13, "schedule/1/paragraph/2"),
  (14, "schedule/1/crossheading/alteration-of-offending-work"),
  (15, "schedule/1/paragraph/3"),
  (16, "schedule/1/crossheading/obtaining-of-report-where-paragraph-3-notice-given"),
  (17, "schedule/1/paragraph/4"),
  (18, "schedule/1/crossheading/appeal-against-a-paragraph-3-notice"),
  (19, "schedule/1/paragraph/5"),
  (20, "schedule/1/crossheading/power-to-enter-premises"),
  (21, "schedule/1/paragraph/6"),
  (22, "schedule/1/crossheading/tests-for-conformity-with-the-requirements-of-this-measure"),
  (23, "schedule/1/paragraph/7"),
  (24, "schedule/1/crossheading/compensation-for-damage"),
  (25, "schedule/1/paragraph/8"),
  (26, "schedule/1/crossheading/procedure-on-appeal-or-application"),
  (27, "schedule/1/paragraph/9"),
  (28, "schedule/1/crossheading/obstruction"),
  (29, "schedule/1/paragraph/10"),
  (30, "schedule/2"),
  (31, "schedule/2/crossheading/effect-of-initial-notice-under-part-2-of-the-1984-act"),
  (32, "schedule/2/paragraph/1"),
  (33, "schedule/2/crossheading/effect-of-public-bodys-notice-under-part-2-of-the-1984-act"),
  (34, "schedule/2/paragraph/2")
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
  (9, .prospective),
  (10, .prospective),
  (11, .repealed),
  (12, .prospective),
  (13, .repealed),
  (14, .prospective),
  (15, .repealed),
  (16, .prospective),
  (17, .repealed),
  (18, .prospective),
  (19, .repealed),
  (20, .prospective),
  (21, .repealed),
  (22, .prospective),
  (23, .repealed),
  (24, .prospective),
  (25, .repealed),
  (26, .prospective),
  (27, .repealed),
  (28, .prospective),
  (29, .repealed),
  (30, .prospective),
  (31, .prospective),
  (32, .repealed),
  (33, .prospective),
  (34, .repealed)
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

end WelshLaw.MWA_2011_3
