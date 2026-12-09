import WelshLaw.Basic
set_option maxRecDepth 200000
set_option maxHeartbeats 0
/-! Playing Fields (Community Involvement in Disposal Decisions) (Wales) Measure 2010 (mwa/2010/6), as published on legislation.gov.uk (revised, 2010-12-15). 34 provisions. -/
namespace WelshLaw.MWA_2010_6
open WelshLaw

/-- Printed path of every provision (and of every unresolved reference target), by id. -/
def paths : List (Nat × String) := [
  (0, "section/1"),
  (1, "section/1/1"),
  (2, "section/1/2"),
  (3, "section/1/2/a"),
  (4, "section/1/2/b"),
  (5, "section/1/2/c"),
  (6, "section/1/2/d"),
  (7, "section/1/2/e"),
  (8, "section/1/2/f"),
  (9, "section/1/2/g"),
  (10, "section/1/2/g/i"),
  (11, "section/1/2/g/ii"),
  (12, "section/1/2/h"),
  (13, "section/1/2/i"),
  (14, "section/1/2/j"),
  (15, "section/1/2/k"),
  (16, "section/1/2/l"),
  (17, "section/1/3"),
  (18, "section/2"),
  (19, "section/2/1"),
  (20, "section/2/2"),
  (21, "section/2/2/a"),
  (22, "section/2/2/b"),
  (23, "section/2/2/c"),
  (24, "section/2/3"),
  (25, "section/3"),
  (26, "section/3/1"),
  (27, "section/3/2"),
  (28, "section/4"),
  (29, "section/4/1"),
  (30, "section/4/2"),
  (31, "section/5"),
  (32, "section/5/1"),
  (33, "section/5/2")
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
def refsInForce : List Nat := [1]
def refsProspective : List Nat := []

theorem refs_in_force : refsInForce.all inForce = true := by decide +kernel
theorem refs_prospective : refsProspective.all exists_ = true := by decide +kernel

/-- Printed numbers of in-force siblings, coded as Nats. -/
def siblingNumbers : List (List Nat) := [[0, 1, 2], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [11, 15], [0, 1, 2], [3, 4, 5], [0, 1], [0, 1], [0, 1]]
theorem numbering_ok : siblingNumbers.all (fun g => decide g.Nodup) = true := by decide +kernel

end WelshLaw.MWA_2010_6
