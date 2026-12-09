import WelshLaw.Basic
set_option maxRecDepth 200000
set_option maxHeartbeats 0
/-! National Health Service Finance (Wales) Act 2014 (anaw/2014/2), as published on legislation.gov.uk (revised, 2014-04-01). 17 provisions. -/
namespace WelshLaw.ANAW_2014_2
open WelshLaw

/-- Printed path of every provision (and of every unresolved reference target), by id. -/
def paths : List (Nat × String) := [
  (0, "crossheading/introduction"),
  (1, "section/1"),
  (2, "crossheading/amendments-to-the-national-health-service-wales-act-2006"),
  (3, "section/2"),
  (4, "section/2/1"),
  (5, "section/2/2"),
  (6, "section/2/3"),
  (7, "section/2/4"),
  (8, "section/2/5"),
  (9, "section/2/6"),
  (10, "section/2/7"),
  (11, "section/2/8"),
  (12, "section/2/9"),
  (13, "crossheading/general"),
  (14, "section/3"),
  (15, "section/3/1"),
  (16, "section/3/2")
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
  (16, .inForce)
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
def siblingNumbers : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7, 8], [0, 1]]
theorem numbering_ok : siblingNumbers.all (fun g => decide g.Nodup) = true := by decide +kernel

end WelshLaw.ANAW_2014_2
