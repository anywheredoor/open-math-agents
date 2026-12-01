import Mathlib

namespace BSD.CongruentKummerLattices

private def rationalRows : List (ℕ × ℕ) :=
  [(1, 24), (21, 14), (1, 12), (12, 26), (1, 60), (60, 62)]

private def mixedRows : List (ℕ × ℕ) :=
  let free := rationalRows.take 4
  free ++ free.map (fun (x, y) => (x, x ^^^ y)) ++ rationalRows.drop 4

private def combine (rows : List (ℕ × ℕ)) (mask : ℕ) : ℕ × ℕ :=
  rows.zipIdx.foldl (fun (x, y) ((u, v), i) =>
    if mask.testBit i then (x ^^^ u, y ^^^ v) else (x, y)) (0, 0)

private def clears (rows : List (ℕ × ℕ)) (classes : List ℕ) (mask : ℕ) : Bool :=
  let (x, y) := combine rows mask
  classes.contains x && classes.contains y

theorem real_kernel : ((List.range 64).filter (clears rationalRows [0, 14, 48, 62])) =
      [0, 20, 45, 57] ∧
    ((List.range 64).filter (clears rationalRows [0, 48])) = [0, 20, 45, 57] := by
  decide

set_option maxRecDepth 4096 in
theorem imaginary_kernel : ((List.range 1024).filter (clears mixedRows [0, 1])) =
    [0, 17, 39, 54, 68, 85, 99, 114, 140, 157, 171, 186, 200, 217, 239, 254] := by
  decide

private def reductionOrder (p : ℕ) : ℕ :=
  1 + ((List.range p).flatMap fun x => (List.range p).filter fun y =>
    (y : ℤ) ^ 2 % p == ((x : ℤ)^3 - 57715^2 * x) % p).length

theorem split_torsion_bound :
    (37 : ℕ).Prime ∧ (53 : ℕ).Prime ∧
    (13^2 : ℤ) % 37 = 1649 % 37 ∧ (12^2 : ℤ) % 37 = 70 % 37 ∧
    (6^2 : ℤ) % 37 = (-1) % 37 ∧
    (18^2 : ℤ) % 53 = 1649 % 53 ∧ (21^2 : ℤ) % 53 = 70 % 53 ∧
    (23^2 : ℤ) % 53 = (-1) % 53 ∧
    reductionOrder 37 = 36 ∧ reductionOrder 53 = 68 ∧ Nat.gcd 36 68 = 4 := by
  decide

private abbrev Q70 := ℤ × ℤ

private def plus (x y : Q70) : Q70 := (x.1 + y.1, x.2 + y.2)
private def times (x y : Q70) : Q70 := (x.1 * y.1 + 70 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private def scale (n : ℤ) (x : Q70) : Q70 := (n * x.1, n * x.2)

private def orderAtLeast (x : Q70) (n : ℕ) : Bool :=
  (x.1 % (2 : ℤ)^((n + 1) / 2) == 0) && (x.2 % (2 : ℤ)^(n / 2) == 0)

private def dyadicSteps (n : ℤ) : List Q70 :=
  let pi : Q70 := (0, 1)
  let pi2 := times pi pi
  let a1 : Q70 := (2, 0)
  let a2 := plus (2, 0) (scale 3 pi)
  let a3 := times a1 pi
  let a4 := plus (plus (3 - n^2, 0) (scale 4 pi)) (scale 3 pi2)
  let a6 := plus (plus (plus (1 - n^2, 0) (scale (3 - n^2) pi)) (scale 2 pi2)) (times pi2 pi)
  let a3' := plus a3 (scale 2 pi2)
  let a4' := plus a4 (scale (-1) (times a1 pi2))
  let a6' := plus (plus a6 (scale (-1) (times a3 pi2))) (scale (-1) (times pi2 pi2))
  let a3'' := plus a3' (times a1 pi2)
  let a6'' := plus (plus (plus a6' (times a4' pi2)) (times a2 (times pi2 pi2)))
    (times (times pi2 pi2) pi2)
  [a2, a3, a6, a4', a6', a3'', a6'']

private def checkOrders : List Q70 → List ℕ → Bool
  | [], [] => true
  | x :: xs, n :: ns => orderAtLeast x n && !(orderAtLeast x (n + 1)) && checkOrders xs ns
  | _, _ => false

theorem dyadic_steps : checkOrders (dyadicSteps 1) [1, 3, 4, 5, 5, 3, 6] = true ∧
    checkOrders (dyadicSteps 3) [1, 3, 4, 5, 5, 3, 7] = true := by
  decide

theorem isogeny_factors (d : ℚ) (hd : d ≠ 0) :
    ((d^2 * 16) / (8 * d * 16)) / ((d / 2) * (2^22 / 2^16)) = 1 / 256 ∧
    (4^4 : ℚ) / 4^2 = 16 ∧ (8^8 : ℚ) / 64^2 = 4096 ∧
    (4096 : ℚ) / 16^2 = 16 ∧
    (1 / 16 : ℚ) * (1 / 4) * (1 / 4) * 16 = 1 / 16 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  field_simp
  ring

#print axioms real_kernel
#print axioms imaginary_kernel
#print axioms split_torsion_bound
#print axioms dyadic_steps
#print axioms isogeny_factors

end BSD.CongruentKummerLattices
