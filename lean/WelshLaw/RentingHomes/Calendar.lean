/-! Calendar dates and calendar-month arithmetic, as used to compute periods in the
    Renting Homes (Wales) Act 2016.

    Conventions (stated, not proved):
    * “month” means calendar month (Legislation (Wales) Act 2019, Sch. 1).
    * N months after day D is the corresponding date N months later; where that month has no
      corresponding date, it is the last day of that month (the corresponding date rule,
      Dodds v Walker [1981] 1 WLR 1027, HL).
    * “the period of N months starting with D” therefore ends at the end of the day before
      `addMonths D N`, so the first day after the period is `addMonths D N`.
    * Dates are compared in calendar order (year, then month, then day). -/
namespace WelshLaw.RentingHomes

structure Date where
  y : Nat
  m : Nat
  d : Nat
  deriving DecidableEq, Repr

def isLeap (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def daysIn (y m : Nat) : Nat :=
  if m == 2 then (if isLeap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

/-- A real calendar date. -/
def Date.valid (x : Date) : Bool := 1 ≤ x.m && x.m ≤ 12 && 1 ≤ x.d && x.d ≤ daysIn x.y x.m

/-- The date `n` calendar months after `x` (corresponding date rule). -/
def addMonths (x : Date) (n : Nat) : Date :=
  let t := x.m - 1 + n
  let y := x.y + t / 12
  let m := t % 12 + 1
  ⟨y, m, min x.d (daysIn y m)⟩

/-- The day before `x`. -/
def Date.pred (x : Date) : Date :=
  if x.d > 1 then ⟨x.y, x.m, x.d - 1⟩
  else if x.m > 1 then ⟨x.y, x.m - 1, daysIn x.y (x.m - 1)⟩
  else ⟨x.y - 1, 12, 31⟩

/-- Calendar order. -/
def le (a b : Date) : Bool :=
  a.y < b.y || (a.y == b.y && (a.m < b.m || (a.m == b.m && a.d ≤ b.d)))

/-- Strictly earlier in calendar order. -/
def lt (a b : Date) : Bool :=
  a.y < b.y || (a.y == b.y && (a.m < b.m || (a.m == b.m && a.d < b.d)))

/-- Every date of the years `y₀ … y₀ + k - 1`, in order. -/
def datesOfYears (y₀ k : Nat) : List Date :=
  (List.range k).flatMap fun i =>
    (List.range 12).flatMap fun j =>
      (List.range (daysIn (y₀ + i) (j + 1))).map fun e => ⟨y₀ + i, j + 1, e + 1⟩

/-- Adding months preserves calendar order. This is what lets a statement about the
    earliest permitted day carry over to every later day. -/
theorem addMonths_mono (a b : Date) (n : Nat) (ha : 1 ≤ a.m) (ha12 : a.m ≤ 12) (hb : 1 ≤ b.m)
    (h : le a b = true) : le (addMonths a n) (addMonths b n) = true := by
  unfold le at h ⊢
  unfold addMonths
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  rcases h with h | ⟨hy, h | ⟨hm, hd⟩⟩
  · -- a is in an earlier year
    have : 12 * a.y + (a.m - 1 + n) < 12 * b.y + (b.m - 1 + n) := by omega
    by_cases hy' : a.y + (a.m - 1 + n) / 12 < b.y + (b.m - 1 + n) / 12
    · exact Or.inl hy'
    · right; constructor
      · omega
      · left; omega
  · -- same year, earlier month
    by_cases hy' : a.y + (a.m - 1 + n) / 12 < b.y + (b.m - 1 + n) / 12
    · exact Or.inl hy'
    · right; constructor
      · omega
      · left; omega
  · -- same year and month, earlier or equal day
    right; refine ⟨by omega, Or.inr ⟨by omega, ?_⟩⟩
    rw [hy, hm]
    omega

theorem le_trans' (a b c : Date) (h₁ : le a b = true) (h₂ : le b c = true) : le a c = true := by
  unfold le at *
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  omega

end WelshLaw.RentingHomes
