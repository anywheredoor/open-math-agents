import AffineOrbitPaths
import Mathlib.Data.Nat.ModEq

namespace CollatzResearch

theorem shifted_ternary_partner_joins_on_residue (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2))
    {n M r D inv root b center : Nat} {main other : List OrbitMove} {finish : AffineBranch}
    (D_pos : 0 < D) (residue : n % M = r) (divides : D ∣ n + center)
    (inverse : Nat.ModEq M (inv * D) 1) (computed : (inv * (r + center)) % M = root)
    (M_div : 2 ^ b ∣ M) (large : center ≤ D * root) (partner_pos : center ≤ root / 2 ^ b)
    (path : checkedPath (D * M, D * root - center) main = some finish)
    (anchor : checkedPath (M / 2 ^ b, root / 2 ^ b - center) other = some finish) :
    label ((n + center) / (D * 2 ^ b) - center) = label n := by
  obtain ⟨g, form⟩ := divides
  have same : Nat.ModEq M n r := by
    change n % M = r % M
    rw [← residue, Nat.mod_mod]
  have unscaled : Nat.ModEq M (inv * (n + center)) g := by
    rw [form, ← Nat.mul_assoc]
    simpa only [Nat.one_mul] using inverse.mul_right g
  have g_mod : g % M = root := by
    have agree : g % M = (inv * (r + center)) % M := unscaled.symm.trans ((same.add_right center).mul_left inv)
    exact agree.trans computed
  let u := g / M
  have g_form : g = M * u + root := by
    dsimp only [u]
    rw [← g_mod, Nat.add_comm, Nat.mod_add_div]
  have n_form : n = D * M * u + (D * root - center) := by
    have expanded : n = D * g - center := by rw [← form]; omega
    rw [expanded, g_form, Nat.mul_add, ← Nat.mul_assoc, Nat.add_sub_assoc large]
  have half : g / 2 ^ b = M / 2 ^ b * u + root / 2 ^ b := by
    rw [g_form,
      show M * u = 2 ^ b * (M / 2 ^ b * u) by rw [← Nat.mul_assoc, Nat.mul_div_cancel_left' M_div],
      Nat.mul_add_div (Nat.two_pow_pos b)]
  have partner : (n + center) / (D * 2 ^ b) - center = M / 2 ^ b * u + (root / 2 ^ b - center) := by
    rw [← Nat.div_div_eq_div_mul, form, Nat.mul_div_cancel_left _ D_pos, half,
      Nat.add_sub_assoc partner_pos]
  have full := checkedPath_sound label halve odd_step path u
  have lower := checkedPath_sound label halve odd_step anchor u
  rw [partner, n_form]
  exact lower.trans full.symm

end CollatzResearch
