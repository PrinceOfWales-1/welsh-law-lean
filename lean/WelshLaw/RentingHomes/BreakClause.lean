import WelshLaw.RentingHomes.Calendar
/-! # The landlord's break clause in a two-year fixed term standard contract

Renting Homes (Wales) Act 2016, as amended by the Renting Homes (Amendment) (Wales) Act 2021:

* s194(1): a fixed term standard contract within s194(1A) may contain a term enabling the landlord
  to end the contract **before the end of the fixed term** by notice (a landlord's break clause).
* s194(1A): a contract is within (1A) if (a) it is made for a term of two years or more, or
  (b) it is within Schedule 9C.
* s195(1): the date specified in the notice may not be less than six months after the day on
  which the notice is given (two months for a contract within Schedule 8A: s195A).
* s196(1): the landlord may not give the notice before the end of the period of 18 months
  starting with the occupation date (s196 is not a term of contracts within Schedule 9: s196(4)).
* s201(1): the contract ends on the date specified in the notice.

The contract categories of Schedules 8A, 9 and 9C are transcribed below from the Act. -/
namespace WelshLaw.RentingHomes

/-- The kinds of standard contract the Schedules name, plus `ordinary` for every other
    standard contract (the usual private or social let). -/
inductive Kind where
  | ordinary
  | prohibitedConduct   -- Sch 8A para 1, Sch 9 para 1
  | sch2Notice          -- Sch 8A para 2, Sch 9 para 2, Sch 9C para 1
  | student             -- Sch 8A para 3 only
  | supported           -- Sch 8A para 4, Sch 9 para 3, Sch 9C para 2
  | homeless            -- Sch 8A para 6, Sch 9 para 6, Sch 9C para 4
  | serviceOccupancy    -- Sch 8A para 7, Sch 9 para 7, Sch 9C para 5
  | police              -- Sch 8A para 8, Sch 9 para 8, Sch 9C para 6
  | fireAndRescue       -- Sch 8A para 9, Sch 9 para 9, Sch 9C para 7
  | developmentLand     -- Sch 8A para 10, Sch 9 para 10, Sch 9C para 8
  | shortTermLease      -- Sch 8A para 11, Sch 9 para 11, Sch 9C para 9
  | duringWorks         -- Sch 8A para 12, Sch 9 para 12, Sch 9C para 10
  deriving DecidableEq, Repr

open Kind

def allKinds : List Kind := [ordinary, prohibitedConduct, sch2Notice, student, supported, homeless,
  serviceOccupancy, police, fireAndRescue, developmentLand, shortTermLease, duringWorks]

def sch8A : List Kind := [prohibitedConduct, sch2Notice, student, supported, homeless,
  serviceOccupancy, police, fireAndRescue, developmentLand, shortTermLease, duringWorks]
def sch9 : List Kind := [prohibitedConduct, sch2Notice, supported, homeless,
  serviceOccupancy, police, fireAndRescue, developmentLand, shortTermLease, duringWorks]
def sch9C : List Kind := [sch2Notice, supported, homeless,
  serviceOccupancy, police, fireAndRescue, developmentLand, shortTermLease, duringWorks]

/-- s194(1A): may a contract of this kind, made for `term` months, contain a landlord's break clause? -/
def breakClausePermitted (k : Kind) (term : Nat) : Bool := term ≥ 24 || sch9C.contains k
/-- s195(1) / s195A(1): minimum notice, in months. -/
def noticeMonths (k : Kind) : Nat := if sch8A.contains k then 2 else 6
/-- s196(1), s196(4): months after the occupation date before notice may be given. -/
def barMonths (k : Kind) : Nat := if sch9.contains k then 0 else 18

/-- First day on which notice under the break clause may be given (s196). -/
def earliestNotice (k : Kind) (occ : Date) : Date := addMonths occ (barMonths k)
/-- Earliest date the notice can specify, for notice given on day `n` (s195, s195A). -/
def earliestEnd (k : Kind) (n : Date) : Date := addMonths n (noticeMonths k)
/-- Last day of a fixed term of `term` months beginning on the occupation date. -/
def lastDay (occ : Date) (term : Nat) : Date := (addMonths occ term).pred

/-- Can the break clause end the contract before the end of the fixed term, if the landlord
    gives notice as early as the Act allows? -/
def usableEarliest (k : Kind) (occ : Date) (term : Nat) : Bool :=
  lt (earliestEnd k (earliestNotice k occ)) (lastDay occ term)

theorem addMonths_m (x : Date) (n : Nat) : 1 ≤ (addMonths x n).m ∧ (addMonths x n).m ≤ 12 := by
  unfold addMonths; simp only; omega

theorem not_lt_of_le_of_not_lt (b s l : Date) (h₁ : le b s = true) (h₂ : lt b l = false) :
    lt s l = false := by
  cases hs : lt s l with
  | false => rfl
  | true =>
    have hb : lt b l = true := by
      unfold le at h₁; unfold lt at hs ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h₁ hs ⊢
      omega
    rw [hb] at h₂; exact absurd h₂ (by decide)

/-- If the earliest possible notice cannot end the contract before the last day of the term,
    no permitted notice can. Holds for every date, by `addMonths_mono`. -/
theorem no_notice_works (k : Kind) (occ n s : Date) (term : Nat)
    (h : usableEarliest k occ term = false)
    (hn : le (earliestNotice k occ) n = true) (hnm : 1 ≤ n.m)
    (hs : le (earliestEnd k n) s = true) : lt s (lastDay occ term) = false := by
  have hm := addMonths_m occ (barMonths k)
  have h1 : le (earliestEnd k (earliestNotice k occ)) (earliestEnd k n) = true :=
    addMonths_mono _ _ _ hm.1 hm.2 hnm hn
  exact not_lt_of_le_of_not_lt _ _ _ (le_trans' _ _ _ h1 hs) h

/-- The occupation dates examined: every day of 2023 to 2030 (2,922 days). -/
def occDates : List Date := datesOfYears 2023 8

/-- The only occupation dates from 2023 to 2030 for which the clause can work: 30 and 31 August
    (30 August fails when the 18 months end in a leap-year February). -/
def augustExceptions : List Date := [⟨2023, 8, 30⟩, ⟨2023, 8, 31⟩, ⟨2024, 8, 30⟩, ⟨2024, 8, 31⟩,
  ⟨2025, 8, 30⟩, ⟨2025, 8, 31⟩, ⟨2026, 8, 31⟩, ⟨2027, 8, 30⟩, ⟨2027, 8, 31⟩, ⟨2028, 8, 30⟩,
  ⟨2028, 8, 31⟩, ⟨2029, 8, 30⟩, ⟨2029, 8, 31⟩, ⟨2030, 8, 31⟩]

/-- **Main finding.** For an ordinary contract made for exactly two years, of the 2,922 possible
    occupation dates from 2023 to 2030, a landlord's break clause can end the contract before
    the end of the term for exactly these 14. -/
theorem twoYear_ordinary :
    occDates.filter (fun occ => usableEarliest .ordinary occ 24) = augustExceptions := by
  decide +kernel

/-- The same, stated for every notice the landlord could give and every date it could specify:
    for any other occupation date, no notice the Act permits can end the contract early. -/
theorem twoYear_ordinary_any_notice (occ n s : Date) (hocc : occ ∈ occDates)
    (hx : occ ∉ augustExceptions)
    (hn : le (earliestNotice .ordinary occ) n = true) (hnm : 1 ≤ n.m)
    (hs : le (earliestEnd .ordinary n) s = true) :
    lt s (lastDay occ 24) = false := by
  apply no_notice_works .ordinary occ n s 24 _ hn hnm hs
  cases h : usableEarliest .ordinary occ 24
  · rfl
  · exfalso; apply hx
    rw [← twoYear_ordinary]
    exact List.mem_filter.mpr ⟨hocc, h⟩

/-- The pattern over the whole century: for every occupation date from 1 January 2000 to
    31 December 2099 (36,525 dates), the clause in an ordinary two-year contract can work exactly
    when the occupation date is 31 August, or 30 August where the February 18 months later is
    not in a leap year. -/
theorem twoYear_ordinary_century :
    (datesOfYears 2000 100).all (fun occ =>
      usableEarliest .ordinary occ 24 ==
        (occ.m == 8 && (occ.d == 31 || (occ.d == 30 && !isLeap (occ.y + 2))))) = true := by
  decide +kernel

/-- s194(1A)(a) does permit the clause in such a contract. -/
theorem twoYear_ordinary_permitted : breakClausePermitted .ordinary 24 = true := by decide

/-- One more month of term is enough: at 25 months the clause works for every occupation date. -/
theorem twentyFiveMonth_ordinary : occDates.all (fun occ => usableEarliest .ordinary occ 25) = true := by
  decide +kernel

/-- Every other kind of contract that may have a break clause at two years can use it. -/
theorem twoYear_other_kinds :
    (allKinds.filter (· != .ordinary)).all (fun k =>
      occDates.all (fun occ => usableEarliest k occ 24)) = true := by
  decide +kernel

/-- An example: occupation date 1 March 2025, two-year term to 28 February 2027.
    Earliest notice 1 September 2026; earliest specified date 1 March 2027: after the term. -/
example : earliestNotice .ordinary ⟨2025, 3, 1⟩ = ⟨2026, 9, 1⟩ ∧
    earliestEnd .ordinary ⟨2026, 9, 1⟩ = ⟨2027, 3, 1⟩ ∧
    lastDay ⟨2025, 3, 1⟩ 24 = ⟨2027, 2, 28⟩ := by decide

/-- The exception: occupation date 31 August 2025. The 18-month period ends 27 February 2027,
    so notice may be given on 28 February 2027 for 28 August 2027; the term ends 30 August 2027. -/
example : earliestNotice .ordinary ⟨2025, 8, 31⟩ = ⟨2027, 2, 28⟩ ∧
    earliestEnd .ordinary ⟨2027, 2, 28⟩ = ⟨2027, 8, 28⟩ ∧
    lastDay ⟨2025, 8, 31⟩ 24 = ⟨2027, 8, 30⟩ := by decide

end WelshLaw.RentingHomes
