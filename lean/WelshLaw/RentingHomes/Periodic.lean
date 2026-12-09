import WelshLaw.RentingHomes.BreakClause
/-! # Landlord's notice under a periodic standard contract (ss173–175)

* s175(1): the landlord may not give notice under s173 before the end of the period of six months
  starting with the occupation date (for a substitute contract, of the original contract: s175(2)).
* s174(1): the date specified may not be less than six months after the day the notice is given
  (two months for a contract within Schedule 8A: s174A).

This is often summarised as twelve months' security from the occupation date. The theorems
below compute exactly what the Act gives. -/
namespace WelshLaw.RentingHomes

/-- Earliest date a s173 notice can specify, for an ordinary periodic contract. -/
def earliestS173End (occ : Date) : Date := addMonths (addMonths occ 6) 6

/-- Any permitted notice specifies a date no earlier than `earliestS173End`. -/
theorem s173_lower_bound (occ n s : Date) (hn : le (addMonths occ 6) n = true) (hnm : 1 ≤ n.m)
    (hs : le (addMonths n 6) s = true) : le (earliestS173End occ) s = true := by
  have hm := addMonths_m occ 6
  exact le_trans' _ _ _ (addMonths_mono _ _ 6 hm.1 hm.2 hnm hn) hs

/-- The occupation dates, from 2023 to 2030, for which the earliest end date falls before the
    first anniversary of the occupation date. -/
def shortOfAYear : List Date := occDates.filter (fun occ => lt (earliestS173End occ) (addMonths occ 12))

/-- For most occupation dates the earliest end date is exactly the first anniversary;
    it is never later. -/
theorem s173_never_after_anniversary :
    occDates.all (fun occ => le (earliestS173End occ) (addMonths occ 12)) = true := by
  decide +kernel

/-- It falls short of the anniversary for 54 of the 2,922 occupation dates in 2023–2030,
    all at the end of a month. -/
theorem s173_short_count : shortOfAYear.length = 54 ∧ shortOfAYear.all (fun o => o.d ≥ 29) = true := by
  decide +kernel

/-- The largest shortfall: occupation date 31 August 2025; notice may first be given on
    28 February 2026, for 28 August 2026, three days before the anniversary. -/
example : addMonths ⟨2025, 8, 31⟩ 6 = ⟨2026, 2, 28⟩ ∧ earliestS173End ⟨2025, 8, 31⟩ = ⟨2026, 8, 28⟩ ∧
    addMonths ⟨2025, 8, 31⟩ 12 = ⟨2026, 8, 31⟩ := by decide

end WelshLaw.RentingHomes
