import RoundedGapLifts

namespace CollatzResearch

theorem rounded_four_lift_31 {a p : Nat} (clock : 10 ≤ a)
    (source : (3 : Nat) ^ 4 * p = 2 ^ a + 31) :
    (shortcut^[10]) p = 3 ^ 2 * 2 ^ (a - 10) + 1 :=
  rounded_gap_lift (t := 10) (r := 367) (s := 2) (c := 1)
    clock source (by decide) (by decide) (by decide) (by decide)

theorem rounded_four_lift_43 {a p : Nat} (clock : 7 ≤ a)
    (source : (3 : Nat) ^ 4 * p = 2 ^ a + 43) :
    (shortcut^[7]) p = 3 ^ 0 * 2 ^ (a - 7) + 1 :=
  rounded_gap_lift (t := 7) (r := 59) (s := 0) (c := 1)
    clock source (by decide) (by decide) (by decide) (by decide)

theorem rounded_four_lift_47 {a p : Nat} (clock : 15 ≤ a)
    (source : (3 : Nat) ^ 4 * p = 2 ^ a + 47) :
    (shortcut^[15]) p = 3 ^ 5 * 2 ^ (a - 15) + 1 :=
  rounded_gap_lift (t := 15) (r := 22655) (s := 5) (c := 1)
    clock source (by decide) (by decide) (by decide) (by decide)

theorem rounded_four_lift_55 {a p : Nat} (clock : 7 ≤ a)
    (source : (3 : Nat) ^ 4 * p = 2 ^ a + 55) :
    (shortcut^[7]) p = 3 ^ 0 * 2 ^ (a - 7) + 1 :=
  rounded_gap_lift (t := 7) (r := 7) (s := 0) (c := 1)
    clock source (by decide) (by decide) (by decide) (by decide)

theorem rounded_four_lift_79 {a p : Nat} (clock : 17 ≤ a)
    (source : (3 : Nat) ^ 4 * p = 2 ^ a + 79) :
    (shortcut^[17]) p = 3 ^ 6 * 2 ^ (a - 17) + 1 :=
  rounded_gap_lift (t := 17) (r := 93855) (s := 6) (c := 1)
    clock source (by decide) (by decide) (by decide) (by decide)

end CollatzResearch
