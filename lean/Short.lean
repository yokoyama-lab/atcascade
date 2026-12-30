import ATCascade
namespace ATCascade

/-- Number of generator occurrences in a product. -/
inductive Counted : Nat → Nat → Prop
 | empty : Counted 0 1
 | cons {r a b : Nat} : IsAT a → Counted r b → Counted (r+1) (a*b)

theorem counted_single {a : Nat} (h : IsAT a) : Counted 1 a := by
  simpa using Counted.cons h Counted.empty

theorem Counted.forget {r a : Nat} (h : Counted r a) : ATProd a := by
  induction h with
  | empty => exact ATProd.one
  | cons hg _ ih => exact ATProd.step hg ih

def Split (t m d : Nat) : Prop :=
  ∃ a b : Nat, Counted m a ∧ Counted d b ∧ 0 < b ∧ t * b = a

theorem Split.forget {t m d : Nat} (h : Split t m d) : Reachable t := by
  obtain ⟨a,b,ha,hb,hp,he⟩ := h
  exact ⟨a,b,ha.forget,hb.forget,hp,he⟩

theorem at_49 : IsAT 49 :=
  ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inl ⟨5,4,by decide,rfl⟩)))⟩

theorem at_65 : IsAT 65 :=
  ⟨by decide, Or.inr (Or.inl ⟨6,rfl⟩)⟩

theorem short89 : Split 89 1 1 :=
  ⟨2047,23,counted_single at_2047,counted_single at_23,by decide,rfl⟩

theorem short337 : Split 337 1 1 :=
  ⟨16513,49,counted_single at_16513,counted_single at_49,by decide,rfl⟩

theorem short1361 : Split 1361 2 4 :=
  ⟨505 * 140737354137601,23 * (65 * (524801 * 66559)),
   Counted.cons at_505 (counted_single at_big),
   Counted.cons at_23 (Counted.cons at_65 (Counted.cons at_524801 (counted_single at_66559))),
   by decide,rfl⟩

theorem prefixes1361 :
  524801 * 268172801 = 140737354137601 ∧
  23 * 11659687 = 268172801 ∧
  505 * 11659687 = 5888141935 ∧
  66559 * 88465 = 5888141935 ∧
  65 * 1361 = 88465 ∧
  2^46 ≤ 140737354137601 ∧ 140737354137601 < 2^47 := by decide

theorem noShorter {t m d : Nat} (ht : 1 < t) (h : ¬ IsAT t)
    (hs : Split t m d) : 2 ≤ m+d := by
  obtain ⟨a,b,ha,hb,hp,he⟩ := hs
  cases ha with
  | empty =>
    have hle : t ≤ t*b := Nat.le_mul_of_pos_right t hp
    omega
  | @cons r g y hg hy =>
    cases hb with
    | empty =>
      cases hy with
      | empty =>
        simp only [Nat.mul_one] at he
        exact False.elim (h (he.symm ▸ hg))
      | cons _ _ => omega
    | cons _ _ => omega

theorem lower89 {m d : Nat} (h : Split 89 m d) : 2 ≤ m+d :=
  noShorter (by decide) not_isAT_89 h

theorem lower337 {m d : Nat} (h : Split 337 m d) : 2 ≤ m+d :=
  noShorter (by decide) not_isAT_337 h

#print axioms short89
#print axioms short337
#print axioms short1361
#print axioms prefixes1361
#print axioms lower89
#print axioms lower337
#print axioms Split.forget
end ATCascade
