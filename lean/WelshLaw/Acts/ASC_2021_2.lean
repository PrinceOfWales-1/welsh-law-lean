import WelshLaw.Basic
set_option maxRecDepth 200000
set_option maxHeartbeats 0
/-! Welsh Elections (Coronavirus) Act 2021 (repealed) (asc/2021/2), as published on legislation.gov.uk (revised, 2025-09-10). 22 provisions. -/
namespace WelshLaw.ASC_2021_2
open WelshLaw

/-- Printed path of every provision (and of every unresolved reference target), by id. -/
def paths : List (Nat × String) := [
  (0, "crossheading/main-provisions"),
  (1, "section/1"),
  (2, "section/2"),
  (3, "section/3"),
  (4, "section/4"),
  (5, "section/5"),
  (6, "section/6"),
  (7, "section/7"),
  (8, "section/8"),
  (9, "section/9"),
  (10, "section/10"),
  (11, "section/11"),
  (12, "section/12"),
  (13, "crossheading/supplementary"),
  (14, "section/13"),
  (15, "section/14"),
  (16, "section/15"),
  (17, "crossheading/general"),
  (18, "section/16"),
  (19, "section/17"),
  (20, "section/18"),
  (21, "section/19")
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
  (21, .repealed)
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

end WelshLaw.ASC_2021_2
