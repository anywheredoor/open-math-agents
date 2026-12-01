import OddThenRisePartners

namespace CollatzResearch

def OddThenRiseJoiningExit (length n : Nat) : Prop :=
  (length = 1 ∧ (n % 128 = 21 ∨ n % 256 = 99 ∨ n % 256 = 181)) ∨
  (length = 2 ∧ (n % 256 = 13 ∨ n % 512 = 369 ∨ n % 512 = 387 ∨ n % 512 = 461))

private theorem odd_then_rise_checked_join (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {length n u : Nat} {main other finish : Nat × Nat} {left right : List OrbitMove}
    (native : checkedPath main left = some finish) (partner : checkedPath other right = some finish)
    (form : n = main.1 * u + main.2)
    (comparison : oddThenRisePartner length n = other.1 * u + other.2) :
    label (oddThenRisePartner length n) = label n := by
  have from_main := checkedPath_sound label halve odd_step native u
  have from_other := checkedPath_sound label halve odd_step partner u
  rw [comparison, form]
  exact from_other.trans from_main.symm

theorem odd_then_rise_partner_joins_at_exit (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {length n : Nat} (exit : OddThenRiseJoiningExit length n) :
    label (oddThenRisePartner length n) = label n := by
  rcases exit with ⟨rfl, first | second | third⟩ | ⟨rfl, fourth | fifth | sixth | seventh⟩
  · apply odd_then_rise_checked_join label halve odd_step (u := n / 128)
      (main := (128, 21)) (other := (64, 12)) (finish := (9, 2))
      (left := [.odd, .half, .half, .half, .half, .half, .odd])
      (right := [.half, .half, .odd, .odd, .half, .half]) (by decide) (by decide)
    · change n = 128 * (n / 128) + 21
      omega
    · rw [odd_then_rise_partner_one]
      change (n + 3) / 2 = 64 * (n / 128) + 12
      omega
  · apply odd_then_rise_checked_join label halve odd_step (u := n / 256)
      (main := (256, 99)) (other := (128, 51)) (finish := (27, 11))
      (left := [.odd, .odd, .half, .half, .half, .half, .half, .odd])
      (right := [.odd, .odd, .half, .half, .odd, .half, .half]) (by decide) (by decide)
    · change n = 256 * (n / 256) + 99
      omega
    · rw [odd_then_rise_partner_one]
      change (n + 3) / 2 = 128 * (n / 256) + 51
      omega
  · apply odd_then_rise_checked_join label halve odd_step (u := n / 256)
      (main := (256, 181)) (other := (128, 92)) (finish := (27, 20))
      (left := [.odd, .half, .half, .half, .half, .odd, .half, .odd])
      (right := [.half, .half, .odd, .odd, .odd, .half, .half]) (by decide) (by decide)
    · change n = 256 * (n / 256) + 181
      omega
    · rw [odd_then_rise_partner_one]
      change (n + 3) / 2 = 128 * (n / 256) + 92
      omega
  · apply odd_then_rise_checked_join label halve odd_step (u := n / 256)
      (main := (256, 13)) (other := (256, 17)) (finish := (27, 2))
      (left := [.odd, .half, .half, .odd, .half, .half, .half, .odd])
      (right := [.odd, .half, .odd, .half, .half, .odd, .half, .half]) (by decide) (by decide)
    · change n = 256 * (n / 256) + 13
      omega
    · rw [odd_then_rise_partner_two]
      change n + 4 = 256 * (n / 256) + 17
      omega
  · apply odd_then_rise_checked_join label halve odd_step (u := n / 512)
      (main := (512, 369)) (other := (512, 373)) (finish := (27, 20))
      (left := [.odd, .half, .odd, .half, .half, .half, .half, .half, .odd])
      (right := [.odd, .half, .half, .half, .half, .odd, .odd, .half, .half]) (by decide) (by decide)
    · change n = 512 * (n / 512) + 369
      omega
    · rw [odd_then_rise_partner_two]
      change n + 4 = 512 * (n / 512) + 373
      omega
  · apply odd_then_rise_checked_join label halve odd_step (u := n / 512)
      (main := (512, 387)) (other := (512, 391)) (finish := (81, 62))
      (left := [.odd, .odd, .half, .half, .half, .odd, .half, .half, .odd])
      (right := [.odd, .odd, .odd, .half, .odd, .half, .half, .half, .half]) (by decide) (by decide)
    · change n = 512 * (n / 512) + 387
      omega
    · rw [odd_then_rise_partner_two]
      change n + 4 = 512 * (n / 512) + 391
      omega
  · apply odd_then_rise_checked_join label halve odd_step (u := n / 512)
      (main := (512, 461)) (other := (512, 465)) (finish := (81, 74))
      (left := [.odd, .half, .half, .odd, .half, .half, .odd, .half, .odd])
      (right := [.odd, .half, .odd, .half, .half, .odd, .odd, .half, .half]) (by decide) (by decide)
    · change n = 512 * (n / 512) + 461
      omega
    · rw [odd_then_rise_partner_two]
      change n + 4 = 512 * (n / 512) + 465
      omega

theorem false_with_true_half_avoids_odd_then_rise_joins (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {p k u length : Nat} (form : p = 2 ^ (k + 3) * u - 1) (u_odd : u % 2 = 1)
    (bad : label p = false) (half : label (p / 2) = true) (positive : 0 < length)
    (run : ElevenRiseRun (pureOddThenHalf k u) length) :
    ¬OddThenRiseJoiningExit length ((elevenRise^[length]) (pureOddThenHalf k u)) := by
  intro exit
  have good := pure_odd_then_rise_comparison_true label halve odd_step form u_odd half positive run
  have still_bad := pure_odd_then_rise_exit_false label halve odd_step form u_odd bad run
  rw [odd_then_rise_partner_joins_at_exit label halve odd_step exit, still_bad] at good
  contradiction

#print axioms odd_then_rise_partner_joins_at_exit
#print axioms false_with_true_half_avoids_odd_then_rise_joins

end CollatzResearch
