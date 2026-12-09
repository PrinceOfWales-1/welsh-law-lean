import WelshLaw.Basic
set_option maxRecDepth 200000
set_option maxHeartbeats 0
/-! Health Service Procurement (Wales) Act 2024 (asc/2024/1), as published on legislation.gov.uk (revised, 2024-02-06). 14 provisions. -/
namespace WelshLaw.ASC_2024_1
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
  (7, "section/2/3"),
  (8, "section/3"),
  (9, "section/3/1"),
  (10, "section/3/2"),
  (11, "section/3/3"),
  (12, "section/4"),
  (13, "section/5")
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
  (13, .inForce)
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
def siblingNumbers : List (List Nat) := [[0, 1, 2], [0, 1, 2], [0, 1, 2]]
theorem numbering_ok : siblingNumbers.all (fun g => decide g.Nodup) = true := by decide +kernel

end WelshLaw.ASC_2024_1
