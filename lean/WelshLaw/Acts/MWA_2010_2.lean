import WelshLaw.Basic
set_option maxRecDepth 200000
set_option maxHeartbeats 0
/-! Social Care Charges (Wales) Measure 2010 (repealed) (mwa/2010/2), as published on legislation.gov.uk (revised, 2016-04-06). 19 provisions. -/
namespace WelshLaw.MWA_2010_2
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
  (9, "section/10"),
  (10, "section/11"),
  (11, "section/12"),
  (12, "section/13"),
  (13, "section/14"),
  (14, "section/15"),
  (15, "section/16"),
  (16, "section/17"),
  (17, "section/18"),
  (18, "section/19")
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
  (18, .repealed)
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

end WelshLaw.MWA_2010_2
