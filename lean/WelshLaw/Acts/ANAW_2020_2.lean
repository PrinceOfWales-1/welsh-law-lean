import WelshLaw.Basic
set_option maxRecDepth 200000
set_option maxHeartbeats 0
/-! National Health Service (Indemnities) (Wales) Act 2020 (anaw/2020/2), as published on legislation.gov.uk (revised, 2020-02-27). 22 provisions. -/
namespace WelshLaw.ANAW_2020_2
open WelshLaw

/-- Printed path of every provision (and of every unresolved reference target), by id. -/
def paths : List (Nat × String) := [
  (0, "section/1"),
  (1, "section/1/1"),
  (2, "section/1/2"),
  (3, "section/1/2/a"),
  (4, "section/1/2/b"),
  (5, "section/1/3"),
  (6, "section/1/3/a"),
  (7, "section/1/3/b"),
  (8, "section/1/3/c"),
  (9, "section/1/3/d"),
  (10, "section/1/3/d/i"),
  (11, "section/1/3/d/ii"),
  (12, "section/1/4"),
  (13, "section/1/4/a"),
  (14, "section/1/4/b"),
  (15, "section/1/5"),
  (16, "section/1/6"),
  (17, "section/1/7"),
  (18, "section/1/8"),
  (19, "section/2"),
  (20, "section/2/1"),
  (21, "section/2/2")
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
  (21, .inForce)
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
def siblingNumbers : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [8, 9], [8, 9, 10, 11], [12, 13], [8, 9], [0, 1]]
theorem numbering_ok : siblingNumbers.all (fun g => decide g.Nodup) = true := by decide +kernel

end WelshLaw.ANAW_2020_2
