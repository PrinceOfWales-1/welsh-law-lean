import WelshLaw.Basic
set_option maxRecDepth 200000
set_option maxHeartbeats 0
/-! Safety on Learner Transport (Wales) Measure 2011 (mwa/2011/6), as published on legislation.gov.uk (revised, 2014-10-01). 34 provisions. -/
namespace WelshLaw.MWA_2011_6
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
  (7, "section/7/1"),
  (8, "section/7/2"),
  (9, "section/8"),
  (10, "section/9"),
  (11, "section/10"),
  (12, "section/11"),
  (13, "section/12"),
  (14, "section/13"),
  (15, "section/14"),
  (16, "section/15"),
  (17, "section/15/1"),
  (18, "section/15/2"),
  (19, "section/15/2/a"),
  (20, "section/15/2/b"),
  (21, "section/15/2/c"),
  (22, "section/15/3"),
  (23, "section/15/4"),
  (24, "section/15/5"),
  (25, "section/15/5/a"),
  (26, "section/15/5/b"),
  (27, "section/16"),
  (28, "section/16/1"),
  (29, "section/16/2"),
  (30, "section/17"),
  (31, "schedule"),
  (32, "schedule/crossheading/amendments-to-learner-travel-wales-measure-2008"),
  (33, "schedule/paragraph/wrapper1")
]

def provisions : List (Nat × Status) := [
  (0, .inForce),
  (1, .inForce),
  (2, .inForce),
  (3, .inForce),
  (4, .inForce),
  (5, .inForce),
  (6, .inForce),
  (7, .inForce),
  (8, .inForce),
  (9, .inForce),
  (10, .inForce),
  (11, .inForce),
  (12, .inForce),
  (13, .inForce),
  (14, .inForce),
  (15, .inForce),
  (16, .inForce),
  (17, .inForce),
  (18, .inForce),
  (19, .inForce),
  (20, .inForce),
  (21, .inForce),
  (22, .inForce),
  (23, .inForce),
  (24, .inForce),
  (25, .inForce),
  (26, .inForce),
  (27, .inForce),
  (28, .inForce),
  (29, .inForce),
  (30, .inForce),
  (31, .inForce),
  (32, .inForce),
  (33, .inForce)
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
def siblingNumbers : List (List Nat) := [[0, 1], [0, 1, 2, 3, 4], [5, 6, 7], [5, 6], [0, 1]]
theorem numbering_ok : siblingNumbers.all (fun g => decide g.Nodup) = true := by decide +kernel

end WelshLaw.MWA_2011_6
