import WelshLaw.Basic
set_option maxRecDepth 200000
set_option maxHeartbeats 0
/-! Nurse Staffing Levels (Wales) Act 2016 (anaw/2016/5), as published on legislation.gov.uk (revised, 2021-01-21). 10 provisions. -/
namespace WelshLaw.ANAW_2016_5
open WelshLaw

/-- Printed path of every provision (and of every unresolved reference target), by id. -/
def paths : List (Nat × String) := [
  (0, "section/1"),
  (1, "section/1/1"),
  (2, "section/1/2"),
  (3, "section/1/3"),
  (4, "section/2"),
  (5, "section/2/1"),
  (6, "section/2/2"),
  (7, "section/2/2/a"),
  (8, "section/2/2/b"),
  (9, "section/3")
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
  (9, .inForce)
]

def mask : Nat := maskOf isInForce provisions
def existsMask : Nat := maskOf (fun _ => true) provisions
def inForce (i : Nat) : Bool := member mask i
def exists_ (i : Nat) : Bool := member existsMask i

/-- Targets of references (from any Welsh Act or Measure) that resolve to an in-force provision. -/
def refsInForce : List Nat := [0, 5]
def refsProspective : List Nat := []

theorem refs_in_force : refsInForce.all inForce = true := by decide +kernel
theorem refs_prospective : refsProspective.all exists_ = true := by decide +kernel

/-- Printed numbers of in-force siblings, coded as Nats. -/
def siblingNumbers : List (List Nat) := [[0, 1, 2], [0, 1], [3, 4]]
theorem numbering_ok : siblingNumbers.all (fun g => decide g.Nodup) = true := by decide +kernel

end WelshLaw.ANAW_2016_5
