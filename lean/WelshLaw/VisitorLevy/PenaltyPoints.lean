import WelshLaw.RentingHomes.Calendar
/-! # Visitor Accommodation (Register and Levy) Etc. (Wales) Act 2025: returns and penalty points

The rules modelled (Act of 2025, and the Tax Collection and Management (Wales) Act 2016 ("TCMA")
as amended by Schedule 2 to it):

* s36(5)(a): the filing date for an annual return is 31 May in the following financial year.
* s37(1), (2): a VAP may make annual returns only if its levy for the year is expected not to exceed
  £1000 and its levy for the preceding year did not exceed £1000; otherwise it must make quarterly
  returns. s37(4): a change of frequency takes effect only at the start of a financial year (1 April).
* s37(5) and TCMA s120D: "A VAP that has one or more unexpired penalty points may not change the
  frequency with which they make visitor levy returns."
* TCMA s120A: a VAP that fails to make a return on or before the filing date is liable to a penalty
  point; WRA may award it by notice within 48 weeks (annual returns).
* TCMA s120B: on reaching the threshold (two points, for annual returns) the VAP is liable to £100.
* TCMA s120C(1): a point for an annual return expires at the end of the period of 24 months
  beginning with the filing date of that return.
* TCMA s118 to s120 apply only to "devolved tax" returns (Sch 2 paras 39 to 41), and s120E/s120F
  only when a return is more than 6 / 12 months late. So a return filed a few days late attracts
  only a penalty point.

Months are calendar months, counted by the corresponding date rule (see `Calendar.lean`). -/
namespace WelshLaw.VisitorLevy
open WelshLaw.RentingHomes

/-- s36(5)(a): filing date of the annual return for the financial year ending 31 March `fy`. -/
def filingDate (fy : Nat) : Date := ⟨fy, 5, 31⟩

/-- s120C(1): last day on which a point for the return with filing date `f` is unexpired. -/
def lastUnexpired (f : Date) : Date := (addMonths f 24).pred

/-- A penalty point: the filing date of the late return, and the day WRA awarded it. -/
structure Point where
  filing : Date
  award : Date

def Point.unexpiredOn (p : Point) (d : Date) : Bool := le p.award d && le d (lastUnexpired p.filing)

/-- s37(1), (2): must the VAP make quarterly returns, judged on levy amounts alone? -/
def quarterlyRequired (prevYear expected : Nat) : Bool := prevYear > 1000 || expected > 1000

/-- s37 with s37(5) / s120D: frequency for the coming year, given whether the VAP holds an
unexpired point on 1 April. `true` = annual. A VAP that may file annually does so. -/
def annualNextYear (annualNow holdsPoint : Bool) (prevYear expected : Nat) : Bool :=
  if holdsPoint then annualNow else !quarterlyRequired prevYear expected

/-! ## The calendar facts, for every year from 2026 to 2225 -/

def years : List Nat := (List.range 200).map (· + 2026)

/-- A point for the return due 31 May `fy` is still unexpired on 1 April of `fy + 2`,
and it has expired before 1 June of `fy + 2`. -/
theorem point_window :
    years.all (fun fy =>
      le ⟨fy + 2, 4, 1⟩ (lastUnexpired (filingDate fy)) &&
      lt (lastUnexpired (filingDate fy)) ⟨fy + 2, 6, 1⟩) = true := by
  decide +kernel

/-! ## Result 1: one late return locks the filing frequency for two financial years

Whatever day WRA awards the point, provided it does so before the next 1 April, the VAP holds an
unexpired point on 1 April in each of the next two years, so by s120D its frequency cannot change
on either date, whatever its levy liability. -/
theorem one_point_locks_two_years (fy : Nat) (hfy : fy ∈ years) (a : Date)
    (_haft : le (filingDate fy) a = true) (hbef : le a ⟨fy + 1, 3, 31⟩ = true) :
    (Point.mk (filingDate fy) a).unexpiredOn ⟨fy + 1, 4, 1⟩ = true ∧
    (Point.mk (filingDate fy) a).unexpiredOn ⟨fy + 2, 4, 1⟩ = true := by
  have hw := List.all_eq_true.mp point_window fy hfy
  simp only [Bool.and_eq_true] at hw
  have h1 : le ⟨fy + 1, 3, 31⟩ ⟨fy + 1, 4, 1⟩ = true := by simp [le]
  have h2 : le ⟨fy + 1, 4, 1⟩ ⟨fy + 2, 4, 1⟩ = true := by simp [le]
  have hA1 := le_trans' _ _ _ hbef h1
  have hA2 := le_trans' _ _ _ hA1 h2
  have hE1 := le_trans' _ _ _ h2 hw.1
  simp [Point.unexpiredOn, hA1, hA2, hE1, hw.1]

/-! ## Result 2: late every other year, the VAP never reaches the penalty threshold

Points from returns two years apart never coexist: the earlier one has expired (30 May) before the
later return is even late (1 June, the day after its filing date, is the earliest day a point for
it can be awarded). So a VAP that files one day late in alternate years never holds
two points, never reaches the threshold in s120B, and pays no penalty. -/
theorem alternate_points_never_overlap (fy : Nat) (hfy : fy ∈ years) (a₁ a₂ d : Date)
    (hJun : le ⟨fy + 2, 6, 1⟩ a₂ = true) :
    ((Point.mk (filingDate fy) a₁).unexpiredOn d && (Point.mk (filingDate (fy + 2)) a₂).unexpiredOn d) = false := by
  have hw := List.all_eq_true.mp point_window fy hfy
  simp only [Bool.and_eq_true] at hw
  cases hd₁ : (Point.mk (filingDate fy) a₁).unexpiredOn d <;> simp
  cases hd₂ : le a₂ d <;> simp [Point.unexpiredOn, hd₂]
  -- d ≤ expiry₁ < 1 June ≤ a₂ ≤ d is impossible
  simp only [Point.unexpiredOn, Bool.and_eq_true] at hd₁
  have hJd := le_trans' _ _ _ hJun hd₂
  have hdE := hd₁.2
  have := le_trans' _ _ _ hJd hdE
  simp [lt, le] at hw this; omega

/-! ## Result 3: the £1000 limit in s37 never applies to such a VAP

A concrete run: a hotel whose levy is £20,000 every year. Both VAPs start on annual returns
(TCMA s117A(2): the default where none is chosen). The punctual VAP must move to quarterly returns
at the first 1 April; the VAP that files one day late in 2027, 2029, 2031, … (each point awarded
the next day) stays on annual returns for every year to 2047, and never holds two points. (Result 2 shows
the pattern continues for every year to 2225.) -/

/-- Points of the VAP that is late in alternate years from `fy₀`, awarded on 1 June. -/
def altPoints (fy₀ n : Nat) : List Point :=
  (List.range n).map (fun i => ⟨filingDate (fy₀ + 2 * i), ⟨fy₀ + 2 * i, 6, 1⟩⟩)

def holdsPoint (ps : List Point) (d : Date) : Bool := ps.any (·.unexpiredOn d)
def pointsHeld (ps : List Point) (d : Date) : Nat := (ps.filter (·.unexpiredOn d)).length

/-- Frequency in each financial year `fy₀+1 … fy₀+k` (true = annual), starting annual. -/
def frequencies (ps : List Point) (fy₀ k levy : Nat) : List Bool :=
  ((List.range k).foldl (fun (acc : Bool × List Bool) i =>
      let d : Date := ⟨fy₀ + 1 + i, 4, 1⟩
      let f := annualNextYear acc.1 (holdsPoint ps d) levy levy
      (f, acc.2 ++ [f])) (true, [])).2

theorem punctual_hotel_goes_quarterly :
    frequencies [] 2027 20 20000 = List.replicate 20 false := by decide +kernel

theorem late_hotel_stays_annual :
    frequencies (altPoints 2027 11) 2027 20 20000 = List.replicate 20 true := by decide +kernel

/-- …and on no day from 2027 to 2046 does it hold more than one point, so the threshold of two
(s120B(2)(a)) is never reached and no £100 penalty arises. -/
theorem late_hotel_never_two_points :
    (datesOfYears 2027 20).all (fun d => pointsHeld (altPoints 2027 11) d ≤ 1) = true := by
  decide +kernel

/-! ## Result 4: the daily penalties for not registering stop after day 31 (s7(2), (4), (5))

£100 initially; then £10 for each of the first 30 days after the 30-day initial period; then £1000
for the 31st day. No provision imposes a penalty for any later day. -/
def registrationPenalty (daysAfterInitial : Nat) : Nat :=
  100 + 10 * min daysAfterInitial 30 + (if daysAfterInitial ≥ 31 then 1000 else 0)

theorem registration_penalty_caps (n : Nat) (h : 31 ≤ n) : registrationPenalty n = 1400 := by
  unfold registrationPenalty; split <;> omega

theorem registration_penalty_cliff :
    registrationPenalty 31 - registrationPenalty 30 = 1000 ∧
    registrationPenalty 1000 = registrationPenalty 31 := by decide

end WelshLaw.VisitorLevy
