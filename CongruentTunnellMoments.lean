import Mathlib

namespace BSD.CongruentTunnellMoments

structure Moments where
  x : ℤ
  z : ℤ
  xx : ℤ
  xz : ℤ
  zz : ℤ

private def target : Moments :=
  ⟨1271808, -681984, 54664704000, 7947509760, -51647754240⟩

private def sameResidue : Moments :=
  ⟨-39905280, -18432, -19000653631488, -4261459341312, 3387976298496⟩

private def control : Moments :=
  ⟨-128, 256, -4096, -512, 11264⟩

private def first (m : Moments) (a b : ℤ) : ℤ := a * m.x + b * m.z

private def second (m : Moments) (a b : ℤ) : ℤ :=
  a ^ 2 * m.xx + 2 * a * b * m.xz + b ^ 2 * m.zz

theorem tangent_at_57715 :
    first target 37 69 = 0 ∧ second target 37 69 = -130478993326080 := by
  decide

theorem tangent_at_41 :
    first control 2 1 = 0 ∧ second control 2 1 = -7168 := by
  decide

theorem same_residue_determinant :
    target.x * sameResidue.z - target.z * sameResidue.x = -27238204440576 := by
  decide

theorem no_common_linear_direction (a b : ℚ)
    (h₁ : 1271808 * a - 681984 * b = 0)
    (h₂ : -39905280 * a - 18432 * b = 0) : a = 0 ∧ b = 0 := by
  constructor <;> linarith

/-- The two coefficient tests for the quadratic harmonic theta series have
    independent rows for any unit-modulus nebentype value at three. -/
theorem harmonic_hecke_determinant_ne_zero (u : ℂ) (hu : ‖u‖ = 1) :
    (14 + 18*u) * (-1540 - 828*u) - (-50 + 18*u) * (4 - 324*u) ≠ 0 := by
  intro h
  have hnorm : (55584 : ℂ) * u = -((21360 : ℂ) + 9072*u^2) := by
    linear_combination -h
  have heq := congrArg (fun z : ℂ ↦ ‖z‖) hnorm
  rw [norm_neg] at heq
  have hbound := norm_add_le (21360 : ℂ) ((9072 : ℂ)*u^2)
  rw [← heq] at hbound
  norm_num [norm_mul, norm_pow, hu] at hbound

end BSD.CongruentTunnellMoments

#print axioms BSD.CongruentTunnellMoments.tangent_at_57715
#print axioms BSD.CongruentTunnellMoments.tangent_at_41
#print axioms BSD.CongruentTunnellMoments.same_residue_determinant
#print axioms BSD.CongruentTunnellMoments.no_common_linear_direction
#print axioms BSD.CongruentTunnellMoments.harmonic_hecke_determinant_ne_zero
