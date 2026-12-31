import Short

/-! Worked examples of the paper. Lean checks these statements, not their agreement with the wording of the paper. -/
namespace ATCascade.Examples

/-- Trial division. If p < b^2, the candidates 2 ≤ d < b with d < p suffice. -/
def noSmallDivisor (p b : Nat) : Bool := decide (p < b*b) && (List.range b).all (fun d => d < 2 || p ≤ d || p % d != 0)

/-! Example 1 (Sect. 2): basic stages, extended stages and shifts. -/
theorem ex1_basic : 7 = 2^3-1 ∧ 9 = 2^3+1 ∧ 7 = 2^2+2^1+1 := by decide
theorem ex1_not_basic (k : Nat) : 2^k+1 ≠ 11 ∧ 2^k-1 ≠ 11 := by
  by_cases h : k < 4
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> decide
  · have : 2^4 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
theorem at_11 : IsAT 11 := ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inl ⟨3,1,by decide,rfl⟩)))⟩
/-- One multiplication and no division realize 11. -/
theorem ex1_eleven : Split 11 1 0 := ⟨11,1,counted_single at_11,Counted.empty,by decide,rfl⟩
theorem ex1_22 : 22 = 2*11 := rfl

/-! Example 2 (Sect. 2): linear equations for multiplication by 5. -/
theorem ex2_solution : ∀ y3 y15 : Int, (y3+y15 = 0 ∧ y15 = 1) ↔ (y3 = -1 ∧ y15 = 1) := by omega
theorem ex2_realize : 15 = 5*3 := rfl
theorem ex2_no_solution : ¬ ∃ y9 y15 : Int, 2*y9+y15 = 0 ∧ y15 = 1 := by omega

/-! Example 3 (Sect. 3): costs of the cascade for 89. -/
theorem ex3 : (9+23, 1+4, 36+116) = (32, 5, 152) := rfl

/-! Example 4 (Sect. 5): 2 has order 11 modulo 23 and 89. Only the arithmetic is checked here. -/
theorem ex4 : 2^11-1 = 23*89 ∧ (∀ j < 11, 0 < j → (2^j-1) % 23 ≠ 0 ∧ (2^j-1) % 89 ≠ 0) := by decide

/-! Example 5 (Sect. 6): expansion of a product, for all a and b. -/
theorem ex5 (a b : Nat) : ((2:Int)^a+1)*(2^b-1) = 2^(a+b)-2^a+2^b-1 := by
  rw [Int.pow_add]; grind

/-! Example 6 (Sect. 6): signed binary forms without adjacent nonzero digits. -/
theorem ex6 : (2^2+2^1+1 = 7 ∧ 2^3-1 = 7) ∧ (2^4+2^3-1 = 23 ∧ 2^5-2^3-1 = 23) ∧ 4+3 = 7 ∧ 5+3 = 8 := by decide
theorem ex6_general (j : Nat) : (2:Int)^j+2^(j+1) = -2^j+2^(j+2) := by
  rw [Int.pow_add, Int.pow_add]; omega

/-! Example 7 (Sect. 6): restoring 2^1 when R = -88. -/
theorem ex7 : (1:Int)-89 = -88 ∧ (1+2^1:Int)-89 = -86 ∧ 88 % 2^3 = 0 ∧ 88 % 2^4 ≠ 0 := by decide
theorem ex7_stuck (t : Int) : -86+4*t ≠ 0 := by omega

/-! Examples 8 and 9 (Sect. 7): counting the factors M_j = 2^j - 1. -/
theorem ex8 : 2^6-1 = 63 ∧ 63 = 7*3^2 ∧ 7 = 2^3-1 ∧ 3 = 2^2-1 := by decide
theorem ex9 : 9 = 2^3+1 ∧ 9*(2^3-1) = 2^6-1 := by decide

/-! Example 10 (Sect. 7): total weight of the cascade for 1361. -/
theorem ex10_factor : 505 = 5*101 ∧ 2^47-2^27+1 = 13*23*659*1361*524801 ∧ 66559 = 101*659 ∧ 65 = 5*13 := by decide
theorem ex10_prime : [5,13,23,101,659,1361].all (noSmallDivisor · 37) = true
    ∧ noSmallDivisor 524801 725 = true := by constructor <;> decide +kernel
/-- Weights from the table in the paper. The primes 5 and 13 are absent and have weight 0. -/
theorem ex10_sum :
    let w5:Int := 0; let w13:Int := 0; let w23:Int := -1; let w101:Int := 2
    let w659:Int := -4; let w1361:Int := 9; let w524801:Int := -2
    let P := w13+w23+w659+w1361+w524801
    (w5+w101 = 2 ∧ P = 2 ∧ -w524801 = 2 ∧ -(w101+w659) = 2 ∧ -w23 = 1 ∧ -(w5+w13) = 0)
    ∧ (w5+w101)+P-w524801-(w101+w659)-w23-(w5+w13) = 4*2+1 ∧ (4*2+1:Int) = w1361 := by decide

/-! Example 11 (Sect. 8): 7, 15 and 105 alone cannot realize 5, for any number of stages. -/
theorem val_unique {p u w : Nat} (hp : 0 < p) (hu : ¬ p ∣ u) (hw : ¬ p ∣ w) :
    ∀ m n, p^m*u = p^n*w → m = n
  | 0, 0, _ => rfl
  | 0, n+1, h => absurd ⟨p^n*w, by rw [← Nat.mul_assoc, ← Nat.pow_succ']; simpa using h⟩ hu
  | m+1, 0, h => absurd ⟨p^m*u, by rw [← Nat.mul_assoc, ← Nat.pow_succ']; simpa using h.symm⟩ hw
  | m+1, n+1, h => by
      have : p^m*u = p^n*w := by
        rw [Nat.pow_succ', Nat.pow_succ', Nat.mul_assoc, Nat.mul_assoc] at h
        exact Nat.eq_of_mul_eq_mul_left hp h
      rw [val_unique hp hu hw m n this]
theorem not_dvd {p q r x y : Nat} (h1 : p ≠ 1) (hq : Nat.Coprime p q) (hr : Nat.Coprime p r) : ¬ p ∣ q^x*r^y := fun h =>
  h1 (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.mul_right (Nat.Coprime.pow_right x hq) (Nat.Coprime.pow_right y hr)) h)
theorem ex11 (a b c a' b' c' : Nat) : 5*(7^a*15^b*105^c) ≠ 7^a'*15^b'*105^c' := by
  intro h
  have e15 : ∀ n, 15^n = 3^n*5^n := fun n => by rw [← Nat.mul_pow]
  have e105 : ∀ n, 105^n = 3^n*5^n*7^n := fun n => by rw [← Nat.mul_pow, ← Nat.mul_pow]
  rw [e15, e15, e105, e105] at h
  have h3 : 3^(b+c)*(5^(b+c+1)*7^(a+c)) = 3^(b'+c')*(5^(b'+c')*7^(a'+c')) := by
    simp only [Nat.pow_add, Nat.pow_one]; grind
  have h5 : 5^(b+c+1)*(3^(b+c)*7^(a+c)) = 5^(b'+c')*(3^(b'+c')*7^(a'+c')) := by
    simp only [Nat.pow_add, Nat.pow_one]; grind
  have v3 := val_unique (by decide) (not_dvd (by decide) (by decide) (by decide)) (not_dvd (by decide) (by decide) (by decide)) _ _ h3
  have v5 := val_unique (by decide) (not_dvd (by decide) (by decide) (by decide)) (not_dvd (by decide) (by decide) (by decide)) _ _ h5
  omega
/-- Nothing can be removed: each prime factor of a constant divides another constant or the target 5. -/
theorem ex11_no_removal : (15 % 3 = 0 ∧ 105 % 3 = 0) ∧ (7 % 7 = 0 ∧ 105 % 7 = 0) ∧ 5 % 5 = 0 ∧ 15 = 3*5 ∧ 105 = 3*5*7 := by decide

/-- Second half of Example 2: 9 and 15 alone cannot realize 5, for any number of stages. -/
theorem ex2_general (a b c d : Nat) : 5*(9^a*15^b) ≠ 9^c*15^d := by
  intro h
  have e15 : ∀ n, 15^n = 3^n*5^n := fun n => by rw [← Nat.mul_pow]
  have e9 : ∀ n, 9^n = 3^n*3^n := fun n => by rw [← Nat.mul_pow]
  rw [e15, e15, e9, e9] at h
  have h3 : 3^(a+a+b)*(5^(b+1)*7^0) = 3^(c+c+d)*(5^d*7^0) := by
    simp only [Nat.pow_add, Nat.pow_one]; grind
  have h5 : 5^(b+1)*(3^(a+a+b)*7^0) = 5^d*(3^(c+c+d)*7^0) := by
    simp only [Nat.pow_add, Nat.pow_one]; grind
  have v3 := val_unique (by decide) (not_dvd (by decide) (by decide) (by decide)) (not_dvd (by decide) (by decide) (by decide)) _ _ h3
  have v5 := val_unique (by decide) (not_dvd (by decide) (by decide) (by decide)) (not_dvd (by decide) (by decide) (by decide)) _ _ h5
  omega

/-! Example 12 (Sect. 8): the stopping condition. -/
theorem ex12 : (100+50+2)*2^2 = 608 ∧ 608 ≤ 641 ∧ 100+50+1 = 151 ∧ 2*151+1 = 303 ∧ 2*303+1 = 607 ∧ 607 ≤ 640 := by decide

/-! Example 13 (Sect. 9): the conditions of Theorem 6. The theorem itself is not formalized. -/
def cond (A B C D E F : Int) : Prop := F = 0 ∧ D = E ∧ A-B-C+D = 0
theorem ex13 : cond 1 1 0 0 0 0 ∧ ¬ cond 1 0 0 0 0 0 ∧ ¬ cond 0 0 0 1 0 0 ∧ (1-0-0+0:Int) = 1 := by unfold cond; decide
theorem at_ab : IsAT (1567*2593) :=
  ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨22,17,by decide,by decide +kernel⟩)))))⟩
theorem ex13_ab : Split (1567*2593) 1 0 := ⟨_,1,counted_single at_ab,Counted.empty,by decide,by decide⟩

/-! Example 14 (Sect. 10): equal remainder and equal valuation. -/
theorem ex14 : 2^6 % 9 = 1 ∧ (2^18-1) = 4161*(2^6-1) ∧ 4161 = 3*19*73 ∧ 4161 % 9 = 3 ∧ 4161 % 3 = 0 ∧ 4161 % 3^2 ≠ 0 := by decide

end ATCascade.Examples
open ATCascade.Examples
#print axioms ex1_basic
#print axioms ex1_not_basic
#print axioms at_11
#print axioms ex1_eleven
#print axioms ex1_22
#print axioms ex2_solution
#print axioms ex2_realize
#print axioms ex2_no_solution
#print axioms ex3
#print axioms ex4
#print axioms ex5
#print axioms ex6
#print axioms ex6_general
#print axioms ex7
#print axioms ex7_stuck
#print axioms ex8
#print axioms ex9
#print axioms ex10_factor
#print axioms ex10_prime
#print axioms ex10_sum
#print axioms val_unique
#print axioms not_dvd
#print axioms ex11
#print axioms ex11_no_removal
#print axioms ex2_general
#print axioms ex12
#print axioms ex13
#print axioms at_ab
#print axioms ex13_ab
#print axioms ex14
