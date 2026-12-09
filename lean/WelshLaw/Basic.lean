/-! Shared definitions for the model of Welsh primary legislation. -/
namespace WelshLaw

inductive Status where
  | inForce
  | prospective
  | repealed
  deriving DecidableEq, Repr

/-- Bit set of the ids whose status satisfies `keep`. Computed by the kernel from the provision table. -/
def maskOf (keep : Status → Bool) (ps : List (Nat × Status)) : Nat :=
  ps.foldl (fun m p => if keep p.2 then m ||| (1 <<< p.1) else m) 0

def isInForce : Status → Bool
  | .inForce => true
  | _ => false

def member (mask i : Nat) : Bool := (mask >>> i) % 2 == 1

end WelshLaw
