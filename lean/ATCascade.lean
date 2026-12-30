/- Admissible factors and reachability for Axelsen–Thomsen cascades.
   The initial constructions use 2, 3 and 7 stages. Short.lean gives
   the counted 2, 2 and 6 stage witnesses used in the paper. -/
namespace ATCascade

/-- Rewriting subtractions as additions avoids truncated subtraction on Nat. -/
def IsAT (n : Nat) : Prop :=
  1 < n ∧ (
  n = 2
  ∨ (∃ k, n = 2 ^ k + 1)
  ∨ (∃ k, n + 1 = 2 ^ k)
  ∨ (∃ k l, l < k ∧ n = 2 ^ k + 2 ^ l + 1)
  ∨ (∃ k l, l < k ∧ n + 2 ^ l = 2 ^ k + 1)
  ∨ (∃ k l, l < k ∧ n + 1 = 2 ^ k + 2 ^ l)
  ∨ (∃ k l, l < k ∧ n + 2 ^ l + 1 = 2 ^ k))

/-- Products of admissible factors, including the empty product. -/
inductive ATProd : Nat → Prop
  | one : ATProd 1
  | step {a n : Nat} : IsAT a → ATProd n → ATProd (a * n)

def Reachable (c : Nat) : Prop :=
  ∃ A B : Nat, ATProd A ∧ ATProd B ∧ 0 < B ∧ c * B = A

theorem at_2047 : IsAT 2047 := by
  refine ⟨by decide, Or.inr (Or.inr (Or.inl ⟨11, ?_⟩))⟩; rfl

theorem at_23 : IsAT 23 := by
  refine ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨4, 3, by decide, ?_⟩)))))⟩; rfl

theorem at_16513 : IsAT 16513 := by
  refine ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inl ⟨14, 7, by decide, ?_⟩)))⟩; rfl

theorem at_7 : IsAT 7 := by
  refine ⟨by decide, Or.inr (Or.inr (Or.inl ⟨3, ?_⟩))⟩; rfl

theorem at_505 : IsAT 505 := by
  refine ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨9, 3, by decide, ?_⟩))))⟩; rfl

theorem at_big : IsAT 140737354137601 := by
  refine ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨47, 27, by decide, ?_⟩))))⟩; rfl

theorem at_5 : IsAT 5 := by
  refine ⟨by decide, Or.inr (Or.inl ⟨2, ?_⟩)⟩; rfl

theorem at_13 : IsAT 13 := by
  refine ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inl ⟨3, 2, by decide, ?_⟩)))⟩; rfl

theorem at_66559 : IsAT 66559 := by
  refine ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨16, 10, by decide, ?_⟩)))))⟩; rfl

theorem at_524801 : IsAT 524801 := by
  refine ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inl ⟨19, 9, by decide, ?_⟩)))⟩; rfl

theorem ATProd.single {a : Nat} (h : IsAT a) : ATProd a := by
  have := ATProd.step h ATProd.one
  simpa using this

theorem reachable_89 : Reachable 89 := by
  refine ⟨2047, 23, ATProd.single at_2047, ATProd.single at_23, by decide, ?_⟩
  rfl

theorem reachable_337 : Reachable 337 := by
  refine ⟨16513, 7 * 7, ATProd.single at_16513,
          ATProd.step at_7 (ATProd.single at_7), by decide, ?_⟩
  rfl

theorem reachable_1361 : Reachable 1361 := by
  refine ⟨505 * 140737354137601,
          5 * (13 * (23 * (66559 * 524801))),
          ATProd.step at_505 (ATProd.single at_big),
          ATProd.step at_5 (ATProd.step at_13 (ATProd.step at_23
            (ATProd.step at_66559 (ATProd.single at_524801)))),
          by decide, ?_⟩
  rfl

private theorem two_pow_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private theorem two_pow_pos (k : Nat) : 1 ≤ 2 ^ k := two_pow_mono (Nat.zero_le k)

private theorem exp_lt {k m x : Nat} (h1 : 2 ^ k ≤ x) (h2 : x < 2 ^ m) : k < m := by
  rcases Nat.lt_or_ge k m with h | h
  · exact h
  · have : 2 ^ m ≤ 2 ^ k := two_pow_mono h
    omega

private theorem two_pow_dbl {l k : Nat} (h : l < k) : 2 ^ l + 2 ^ l ≤ 2 ^ k := by
  have h1 : 2 ^ (l + 1) ≤ 2 ^ k := two_pow_mono h
  rw [Nat.pow_succ] at h1
  omega

theorem isAT_bounded {n m : Nat} (hm : n + n + 2 < 2 ^ m) (h : IsAT n) :
    n = 2
    ∨ (∃ k, k < m ∧ n = 2 ^ k + 1)
    ∨ (∃ k, k < m ∧ n + 1 = 2 ^ k)
    ∨ (∃ k, k < m ∧ ∃ l, l < m ∧ n = 2 ^ k + 2 ^ l + 1)
    ∨ (∃ k, k < m ∧ ∃ l, l < m ∧ n + 2 ^ l = 2 ^ k + 1)
    ∨ (∃ k, k < m ∧ ∃ l, l < m ∧ n + 1 = 2 ^ k + 2 ^ l)
    ∨ (∃ k, k < m ∧ ∃ l, l < m ∧ n + 2 ^ l + 1 = 2 ^ k) := by
  obtain ⟨-, h⟩ := h
  rcases h with h | h | h | h | h | h | h
  · exact Or.inl h
  · obtain ⟨k, hk⟩ := h
    have := two_pow_pos k
    exact Or.inr (Or.inl ⟨k, exp_lt (x := n) (by omega) (by omega), hk⟩)
  · obtain ⟨k, hk⟩ := h
    have := two_pow_pos k
    exact Or.inr (Or.inr (Or.inl ⟨k, exp_lt (x := n + 1) (by omega) (by omega), hk⟩))
  · obtain ⟨k, l, _, hk⟩ := h
    have h1 := two_pow_pos k
    have h2 := two_pow_pos l
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨k, exp_lt (x := n) (by omega) (by omega),
       l, exp_lt (x := n) (by omega) (by omega), hk⟩)))
  · obtain ⟨k, l, hs, hk⟩ := h
    have h1 := two_pow_pos k
    have h2 := two_pow_pos l
    have hle : l ≤ k := by omega
    rcases Nat.lt_or_ge l k with hlk | hgt
    · have hd := two_pow_dbl hlk
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨k, exp_lt (x := n + n) (by omega) (by omega),
         l, exp_lt (x := n) (by omega) (by omega), hk⟩))))
    ·
      have he : l = k := Nat.le_antisymm hle hgt
      subst he
      have hn1 : n = 1 := by omega
      subst hn1
      have hm1 : 1 < m := by
        have := exp_lt (k := 2) (m := m) (x := 4) (by decide) (by omega)
        omega
      exact Or.inr (Or.inr (Or.inl ⟨1, hm1, by decide⟩))
  · obtain ⟨k, l, _, hk⟩ := h
    have h1 := two_pow_pos k
    have h2 := two_pow_pos l
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨k, exp_lt (x := n + 1) (by omega) (by omega),
       l, exp_lt (x := n + 1) (by omega) (by omega), hk⟩)))))
  · obtain ⟨k, l, hs, hk⟩ := h
    have h1 := two_pow_pos k
    have h2 := two_pow_pos l
    have hle : l ≤ k := by omega
    rcases Nat.lt_or_ge l k with hlk | hgt
    · have hd := two_pow_dbl hlk
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨k, exp_lt (x := n + n + 2) (by omega) (by omega),
         l, exp_lt (x := n + 1) (by omega) (by omega), hk⟩)))))
    · exfalso
      have he : l = k := Nat.le_antisymm hle hgt
      subst he
      omega

theorem at_2 : IsAT 2 := ⟨by decide, Or.inl rfl⟩

theorem at_10 : IsAT 10 := by
  refine ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inl ⟨3, 0, by decide, ?_⟩)))⟩; rfl

theorem at_57 : IsAT 57 := by
  refine ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨6, 3, by decide, ?_⟩))))⟩; rfl

theorem at_39 : IsAT 39 := by
  refine ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨5, 3, by decide, ?_⟩)))))⟩; rfl

theorem at_14 : IsAT 14 := by
  refine ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨4, 0, by decide, ?_⟩)))))⟩; rfl

theorem not_isAT_0 : ¬ IsAT 0 := fun h => absurd h.1 (by decide)
theorem not_isAT_1 : ¬ IsAT 1 := fun h => absurd h.1 (by decide)

theorem not_isAT_12 : ¬ IsAT 12 := by
  intro h; have hb := isAT_bounded (m := 5) (by decide) h; revert hb; decide

theorem not_isAT_45 : ¬ IsAT 45 := by
  intro h; have hb := isAT_bounded (m := 7) (by decide) h; revert hb; decide

theorem not_isAT_51 : ¬ IsAT 51 := by
  intro h; have hb := isAT_bounded (m := 7) (by decide) h; revert hb; decide

theorem not_isAT_89 : ¬ IsAT 89 := by
  intro h; have hb := isAT_bounded (m := 8) (by decide) h; revert hb; decide

theorem not_isAT_337 : ¬ IsAT 337 := by
  intro h; have hb := isAT_bounded (m := 10) (by decide) h; revert hb; decide

theorem not_isAT_1361 : ¬ IsAT 1361 := by
  intro h; have hb := isAT_bounded (m := 12) (by decide) h; revert hb; decide

theorem isAT_two_pow_add_three (k : Nat) : IsAT (2 ^ k + 3) := by
  match k with
  | 0 => exact ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 0, by decide, by decide⟩)))⟩
  | 1 => exact ⟨by decide, Or.inr (Or.inl ⟨2, by decide⟩)⟩
  | (j + 2) =>
    have hp := two_pow_pos (j + 2)
    refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨j + 2, 1, by omega, ?_⟩)))⟩
    have h2 : (2 : Nat) ^ 1 = 2 := rfl
    omega

theorem isAT_of_exp_eq {n k : Nat} (hn : 1 < n)
    (h : n = 2 ^ k + 2 ^ k + 1 ∨ n + 2 ^ k = 2 ^ k + 1
       ∨ n + 1 = 2 ^ k + 2 ^ k ∨ n + 2 ^ k + 1 = 2 ^ k) : IsAT n := by
  have hd : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  rcases h with h | h | h | h
  · exact ⟨hn, Or.inr (Or.inl ⟨k + 1, by omega⟩)⟩
  · exact absurd hn (by omega)
  · exact ⟨hn, Or.inr (Or.inr (Or.inl ⟨k + 1, by omega⟩))⟩
  · exact absurd h (by omega)

theorem isAT_add_one_via_sum {k : Nat} (hk : 1 < k) : IsAT (2 ^ k + 1) := by
  have hp := two_pow_pos k
  refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, 1, by omega, ?_⟩)))))⟩
  have h2 : (2 : Nat) ^ 1 = 2 := rfl
  omega

theorem isAT_sub_one_via_diff {k n : Nat} (hk : 1 < k) (hn : 1 < n) (h : n + 1 = 2 ^ k) :
    IsAT n := by
  refine ⟨hn, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, 1, by omega, ?_⟩))))⟩
  have h2 : (2 : Nat) ^ 1 = 2 := rfl
  omega

theorem isAT_add_two {k : Nat} (hk : 0 < k) : IsAT (2 ^ k + 2) := by
  have hp := two_pow_pos k
  exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨k, 0, by omega, rfl⟩)))⟩

theorem isAT_sub_three {k n : Nat} (hk : 1 < k) (hn : 1 < n) (h : n + 3 = 2 ^ k) :
    IsAT n := by
  refine ⟨hn, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, 1, by omega, ?_⟩)))))⟩
  have h2 : (2 : Nat) ^ 1 = 2 := rfl
  omega

theorem isAT_of_exp_pred {n j : Nat} (hn : 1 < n)
    (h : n = 2 ^ (j + 1) + 2 ^ j + 1 ∨ n + 2 ^ j = 2 ^ (j + 1) + 1
       ∨ n + 1 = 2 ^ (j + 1) + 2 ^ j ∨ n + 2 ^ j + 1 = 2 ^ (j + 1)) : IsAT n := by
  have e1 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
  have e2 : 2 ^ (j + 2) = 2 ^ (j + 1) + 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
  rcases h with h | h | h | h
  ·
    exact ⟨hn, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j + 2, j, by omega, by omega⟩))))⟩
  ·
    exact ⟨hn, Or.inr (Or.inl ⟨j, by omega⟩)⟩
  ·
    exact ⟨hn, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j + 2, j, by omega, by omega⟩)))))⟩
  ·
    exact ⟨hn, Or.inr (Or.inr (Or.inl ⟨j, by omega⟩))⟩

end ATCascade
