import ScaledShortcut

namespace CollatzResearch

private def signedOddBit (a : Int) : Nat := if a % 2 = 0 then 0 else 1

def signedShortcutOddCount (q : Int) : Nat → Int → Nat
  | 0, _ => 0
  | t + 1, a => signedShortcutOddCount q t (scaledShortcut q a) + signedOddBit a

private theorem scaledShortcut_binary_translate (q a b : Int) :
    scaledShortcut q (a + 2 * b) = scaledShortcut q a + 3 ^ signedOddBit a * b := by
  have same : (a + 2 * b) % 2 = a % 2 := by omega
  by_cases even : a % 2 = 0
  · simp only [scaledShortcut, signedOddBit, same, if_pos even, pow_zero, one_mul]
    omega
  · simp only [scaledShortcut, signedOddBit, same, if_neg even, pow_one]
    omega

/-- A translation by a full dyadic clock keeps the signed parity word,
and its coefficient is precisely the power given by the signed odd count. -/
theorem scaledShortcut_affine_translate (q : Int) (t : Nat) (a b : Int) :
    (scaledShortcut q)^[t] (a + 2 ^ t * b) =
      (scaledShortcut q)^[t] a + 3 ^ signedShortcutOddCount q t a * b := by
  induction t generalizing a b with
  | zero => simp [signedShortcutOddCount]
  | succ t ih =>
    have source : a + 2 ^ (t + 1) * b = a + 2 * (2 ^ t * b) := by rw [pow_succ']; ring
    rw [source, Function.iterate_succ_apply, scaledShortcut_binary_translate]
    rw [show (3 : Int) ^ signedOddBit a * (2 ^ t * b) = 2 ^ t * (3 ^ signedOddBit a * b) by ring]
    rw [ih, Function.iterate_succ_apply, signedShortcutOddCount, pow_add]
    ring

theorem shortcut_affine_from_signed {t n : Nat} {a b : Int} (form : (n : Int) = a + 2 ^ t * b) :
    ((shortcut^[t]) n : Int) =
      (scaledShortcut 1)^[t] a + 3 ^ signedShortcutOddCount 1 t a * b := by
  have cast_transport : (scaledShortcut 1)^[t] (n : Int) = ((shortcut^[t]) n : Int) := by
    simpa only [one_mul] using iterate_scaled_nat (q := 1) (by decide) t n
  rw [← cast_transport, form, scaledShortcut_affine_translate]

theorem scaledShortcut_three_cycle_at_seven (k : Nat) (u : Int) :
    (scaledShortcut 1)^[3 * k] (-7 + 8 ^ k * u) = -7 + 9 ^ k * u := by
  have block (x : Int) : (scaledShortcut 1)^[3] (-7 + 8 * x) = -7 + 9 * x := by
    simpa only [show (2 : Int) ^ 3 = 8 by decide,
      show (scaledShortcut 1)^[3] (-7) = -7 by decide,
      show signedShortcutOddCount 1 3 (-7) = 2 by decide,
      show (3 : Int) ^ 2 = 9 by decide] using scaledShortcut_affine_translate 1 3 (-7) x
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 * k + 3 by omega, Function.iterate_add_apply]
    rw [show (8 : Int) ^ (k + 1) * u = 8 * (8 ^ k * u) by rw [pow_succ]; ring, block]
    rw [show (9 : Int) * (8 ^ k * u) = 8 ^ k * (9 * u) by ring, ih, pow_succ]
    ring

#print axioms shortcut_affine_from_signed
#print axioms scaledShortcut_three_cycle_at_seven

end CollatzResearch
