import ReverseFrontierTransfer

namespace CollatzResearch

private theorem nearby_frontier_transfers (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {n₀ X n : Nat} (smaller : ∀ m, 0 < m → m < n₀ → label m = true)
    (size : 9 * n < 16 * n₀) (source : n ∈ falseDyadicFrontierPrefix label X) :
    n % 8 = 7 ∨
      (n % 8 = 1 ∧ (3 * n + 1) / 4 ∈ falseDyadicFrontierPrefix label ((3 * n + 1) / 4)) ∨
      (n % 16 = 11 ∧ (9 * n + 5) / 8 ∈ falseDyadicFrontierPrefix label ((9 * n + 5) / 8)) := by
  rcases false_frontier_transfer_cases label halve odd_step base source with reverse | small | down | up
  · exact Or.inl reverse.1
  · obtain ⟨_, q, bound, _, entry⟩ := small
    obtain ⟨_, pos, _, failure⟩ := mem_oddTriplingFailurePrefix.mp (Finset.mem_filter.mp entry).1
    have true_triple := smaller (3 * q) (by omega) (by omega)
    exact False.elim (Bool.noConfusion (true_triple.symm.trans failure.2))
  · exact Or.inr (Or.inl down)
  · exact Or.inr (Or.inr up)

private theorem nearby_frontier_rise (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {n₀ X n : Nat} (smaller : ∀ m, 0 < m → m < n₀ → label m = true) (size : 9 * n < 16 * n₀)
    (source : n ∈ falseDyadicFrontierPrefix label X) (three : n % 8 = 3) :
    n % 16 = 11 ∧ (9 * n + 5) / 8 ∈ falseDyadicFrontierPrefix label ((9 * n + 5) / 8) := by
  rcases nearby_frontier_transfers label halve odd_step base smaller size source with seven | down | up
  · omega
  · omega
  · exact up

private def NearbyReverseOrResidues (label : Nat → Bool) (n : Nat) : Prop :=
  (∃ p, 2 * p ≤ 3 * n ∧ p % 8 = 7 ∧ p ∈ falseDyadicFrontierPrefix label p ∧ label (3 * p) = true) ∨
    n % 4096 = 3067 ∨ n % 4096 = 4091

private theorem nearby_seven_is_reverse (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) {n p : Nat}
    (source : p ∈ falseDyadicFrontierPrefix label p) (cap : 2 * p ≤ 3 * n) (seven : p % 8 = 7) :
    NearbyReverseOrResidues label n :=
  Or.inl ⟨p, cap, seven, source, false_frontier_seven_mod_eight_has_true_triple label halve odd_step source seven⟩

private theorem nearby_from_third (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {n z : Nat} (form : n = 1024 * z + 1019) (smaller : ∀ m, 0 < m → m < n → label m = true)
    (source : 1458 * z + 1453 ∈ falseDyadicFrontierPrefix label (1458 * z + 1453)) :
    NearbyReverseOrResidues label n := by
  have size : 9 * (1458 * z + 1453) < 16 * n := by omega
  by_cases zero : z % 4 = 0
  · rcases nearby_frontier_transfers label halve odd_step base smaller size source with seven | down | up <;> omega
  by_cases one : z % 4 = 1
  · exact nearby_seven_is_reverse label halve odd_step source (by omega) (by omega)
  by_cases two : z % 4 = 2
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

private theorem nearby_from_second (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {n s : Nat} (large : 500 ≤ n) (form : n = 128 * s + 123) (smaller : ∀ m, 0 < m → m < n → label m = true)
    (source : 162 * s + 157 ∈ falseDyadicFrontierPrefix label (162 * s + 157)) :
    NearbyReverseOrResidues label n := by
  have size : 9 * (162 * s + 157) < 16 * n := by omega
  by_cases zero : s % 4 = 0
  · rcases nearby_frontier_transfers label halve odd_step base smaller size source with seven | down | up <;> omega
  by_cases one : s % 4 = 1
  · exact nearby_seven_is_reverse label halve odd_step source (by omega) (by omega)
  by_cases two : s % 4 = 2
  · rcases nearby_frontier_transfers label halve odd_step base smaller size source with seven | down | up
    · omega
    · obtain ⟨_, pos, bad⟩ := mem_falseStartPrefix.mp (Finset.mem_filter.mp down.2).1
      have below : (3 * (162 * s + 157) + 1) / 4 < n := by omega
      exact False.elim (Bool.noConfusion ((smaller _ pos below).symm.trans bad))
    · omega
  have three : s % 4 = 3 := by omega
  obtain ⟨digits, moved⟩ := nearby_frontier_rise label halve odd_step base smaller size source (by omega)
  let u := s / 4
  have s_form : s = 4 * u + 3 := by dsimp [u]; omega
  have odd_u : u % 2 = 1 := by omega
  let z := u / 2
  have u_form : u = 2 * z + 1 := by dsimp [z]; omega
  have n_form : n = 1024 * z + 1019 := by omega
  have target : (9 * (162 * s + 157) + 5) / 8 = 1458 * z + 1453 := by rw [s_form, u_form]; omega
  rw [target] at moved
  exact nearby_from_third label halve odd_step base n_form smaller moved

private theorem nearby_from_fiftynine (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {n : Nat} (large : 500 ≤ n) (smaller : ∀ m, 0 < m → m < n → label m = true)
    (source : n ∈ falseDyadicFrontierPrefix label n) (residue : n % 64 = 59) : NearbyReverseOrResidues label n := by
  let t := n / 64
  have form : n = 64 * t + 59 := by dsimp [t]; omega
  have first := (nearby_frontier_rise label halve odd_step base smaller (by omega) source (by omega)).2
  have first_form : (9 * n + 5) / 8 = 72 * t + 67 := by rw [form]; omega
  rw [first_form] at first
  obtain ⟨digits, second⟩ := nearby_frontier_rise label halve odd_step base smaller (by omega) first (by omega)
  have odd_t : t % 2 = 1 := by omega
  let s := t / 2
  have t_form : t = 2 * s + 1 := by dsimp [s]; omega
  have n_form : n = 128 * s + 123 := by omega
  have second_form : (9 * (72 * t + 67) + 5) / 8 = 162 * s + 157 := by rw [t_form]; omega
  rw [second_form] at second
  exact nearby_from_second label halve odd_step base large n_form smaller second

/-- Through three short odd-run transfers, the known hard classes
give a nearby reverse failure or one of two remaining binary classes. -/
theorem least_false_nearby_reverse_or_two_classes (label : Nat → Bool)
    (halve : ∀ n, label (2 * n) = label n)
    (odd_step : ∀ n, label (2 * n + 1) = label (3 * n + 2)) (base : label 1 = true)
    {n : Nat} (large : 500 ≤ n) (bad : label n = false)
    (smaller : ∀ m, 0 < m → m < n → label m = true)
    (hard : n % 8 = 7 ∨ n % 64 = 27 ∨ n % 64 = 59) :
    (∃ p, 2 * p ≤ 3 * n ∧ p % 8 = 7 ∧ p ∈ falseDyadicFrontierPrefix label p ∧ label (3 * p) = true) ∨
      n % 4096 = 3067 ∨ n % 4096 = 4091 := by
  have initial : n ∈ falseDyadicFrontierPrefix label n := by
    apply Finset.mem_filter.mpr ⟨mem_falseStartPrefix.mpr ⟨le_rfl, by omega, bad⟩, ?_⟩
    apply (no_false_dyadic_ancestor_iff label n).mpr
    intro j depth pos
    exact smaller _ pos (Nat.div_lt_self (by omega) (one_lt_pow₀ (by decide) depth.ne'))
  change NearbyReverseOrResidues label n
  rcases hard with seven | twentyseven | fiftynine
  · exact nearby_seven_is_reverse label halve odd_step initial (by omega) seven
  · have moved := (nearby_frontier_rise label halve odd_step base smaller (by omega) initial (by omega)).2
    exact nearby_seven_is_reverse label halve odd_step moved (by omega) (by omega)
  · exact nearby_from_fiftynine label halve odd_step base large smaller initial fiftynine

#print axioms least_false_nearby_reverse_or_two_classes

end CollatzResearch
