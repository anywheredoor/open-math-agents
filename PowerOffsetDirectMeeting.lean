import DyadicMixing
import Mathlib.Tactic.Ring

namespace CollatzResearch

private theorem affine_shortcuts_agree_on_progression {t a b c d r period : Nat}
    (left_stride : 2 ^ t ∣ a * period) (right_stride : 2 ^ t ∣ c * period)
    (first : (shortcut^[t]) (a * r + b) = (shortcut^[t]) (c * r + d))
    (second : (shortcut^[t]) (a * (r + period) + b) = (shortcut^[t]) (c * (r + period) + d))
    (q : Nat) :
    (shortcut^[t]) (a * (r + period * q) + b) = (shortcut^[t]) (c * (r + period * q) + d) := by
  obtain ⟨l, hl⟩ := left_stride
  obtain ⟨h, hh⟩ := right_stride
  let x := a * r + b
  let y := c * r + d
  have left (u : Nat) : a * (r + period * u) + b = x + 2 ^ t * (l * u) := calc
    _ = x + (a * period) * u := by dsimp [x]; ring
    _ = _ := by rw [hl, Nat.mul_assoc]
  have right (u : Nat) : c * (r + period * u) + d = y + 2 ^ t * (h * u) := calc
    _ = y + (c * period) * u := by dsimp [y]; ring
    _ = _ := by rw [hh, Nat.mul_assoc]
  obtain ⟨p, _, f⟩ := iterate_translate t x
  obtain ⟨s, _, g⟩ := iterate_translate t y
  change (shortcut^[t]) x = (shortcut^[t]) y at first
  have left_one : a * (r + period) + b = x + 2 ^ t * l := by simpa only [Nat.mul_one] using left 1
  have right_one : c * (r + period) + d = y + 2 ^ t * h := by simpa only [Nat.mul_one] using right 1
  have next : (shortcut^[t]) (x + 2 ^ t * l) = (shortcut^[t]) (y + 2 ^ t * h) := by
    rwa [left_one, right_one] at second
  rw [f, g, first] at next
  have slopes : p * l = s * h := Nat.add_left_cancel next
  rw [left, right, f, g, first, ← Nat.mul_assoc, ← Nat.mul_assoc, slopes]

/-- Test two representatives of the least dyadic class that fixes both
parity words through the requested ordinary shortcut clock. -/
def powerOffsetDirectMeetingCheck (v r t u : Nat) : Bool :=
  let period := 2 ^ (t - (v + 1))
  let residue := u % period
  let native (q : Nat) := 2 ^ (v + 1) * q + (2 ^ v - 5)
  let comparison (q : Nat) := (3 ^ r * 2 ^ (v + 1)) * q + (3 ^ r * (2 ^ v - 7) + 1)
  decide ((shortcut^[t]) (native residue) = (shortcut^[t]) (comparison residue)) &&
    decide ((shortcut^[t]) (native (residue + period)) = (shortcut^[t]) (comparison (residue + period)))

theorem powerOffsetDirectMeetingCheck_sound {m v r t u : Nat} (lower : 4 ≤ v)
    (factor : (3 : Nat) ^ m + 7 = 2 ^ v * (2 * u + 1))
    (checked : powerOffsetDirectMeetingCheck v r t u = true) :
    (shortcut^[t]) (3 ^ m + 2) = (shortcut^[t]) (3 ^ (m + r) + 1) := by
  let period := (2 : Nat) ^ (t - (v + 1))
  let residue := u % period
  let scale := (2 : Nat) ^ (v + 1)
  have stride : (2 : Nat) ^ t ∣ scale * period := by
    dsimp [scale, period]
    rw [← pow_add]
    exact Nat.pow_dvd_pow 2 (by omega)
  have stride_right : (2 : Nat) ^ t ∣ (3 ^ r * scale) * period := by
    rw [Nat.mul_assoc]
    exact dvd_mul_of_dvd_right stride _
  have room : 7 ≤ (2 : Nat) ^ v := (by decide : 7 ≤ (2 : Nat) ^ 4).trans
    (Nat.pow_le_pow_right (by decide) lower)
  have expanded : (3 : Nat) ^ m + 7 = scale * u + 2 ^ v := by
    dsimp only [scale]
    rw [factor, pow_succ]
    ring
  have left : (3 : Nat) ^ m + 2 = scale * u + (2 ^ v - 5) := calc
    _ = (3 ^ m + 7) - 5 := (Nat.add_sub_cancel (3 ^ m + 2) 5).symm
    _ = _ := by rw [expanded, Nat.add_sub_assoc (by omega : 5 ≤ (2 : Nat) ^ v)]
  have right : (3 : Nat) ^ (m + r) + 1 = (3 ^ r * scale) * u + (3 ^ r * (2 ^ v - 7) + 1) := by
    have pow_form : (3 : Nat) ^ m = ((3 : Nat) ^ m + 7) - 7 := (Nat.add_sub_cancel _ _).symm
    rw [pow_add, pow_form, expanded, Nat.add_sub_assoc room]
    ring
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp checked
  have at_residue := affine_shortcuts_agree_on_progression stride stride_right
    (of_decide_eq_true a) (of_decide_eq_true b) (u / period)
  have split : residue + period * (u / period) = u := Nat.mod_add_div _ _
  change (shortcut^[t]) (scale * (residue + period * (u / period)) + (2 ^ v - 5)) =
    (shortcut^[t]) ((3 ^ r * scale) * (residue + period * (u / period)) + (3 ^ r * (2 ^ v - 7) + 1)) at at_residue
  rwa [split, ← left, ← right] at at_residue

def powerOffsetDirectMeetingWithHigherPower (v t limit u : Nat) : Bool :=
  (List.range (limit + 1)).any (fun r => powerOffsetDirectMeetingCheck v r t u)

theorem powerOffsetDirectMeetingWithHigherPower_sound {m v t limit u : Nat} (lower : 4 ≤ v)
    (factor : (3 : Nat) ^ m + 7 = 2 ^ v * (2 * u + 1))
    (checked : powerOffsetDirectMeetingWithHigherPower v t limit u = true) :
    ∃ r ≤ limit, (shortcut^[t]) (3 ^ m + 2) = (shortcut^[t]) (3 ^ (m + r) + 1) := by
  obtain ⟨r, within, success⟩ := List.any_eq_true.mp checked
  exact ⟨r, by have cut := List.mem_range.mp within; omega, powerOffsetDirectMeetingCheck_sound lower factor success⟩

#print axioms powerOffsetDirectMeetingCheck_sound
#print axioms powerOffsetDirectMeetingWithHigherPower_sound

end CollatzResearch
