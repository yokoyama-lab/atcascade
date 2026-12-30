import Short
namespace ATCascade

theorem at_1919 : IsAT 1919 :=
  ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨11,7,by decide,rfl⟩)))))⟩
theorem at_247 : IsAT 247 :=
  ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨8,3,by decide,rfl⟩)))))⟩

theorem other1361 : Split 1361 2 4 :=
  ⟨1919 * 140737354137601,23 * (247 * (524801 * 66559)),
   Counted.cons at_1919 (counted_single at_big),
   Counted.cons at_23 (Counted.cons at_247 (Counted.cons at_524801 (counted_single at_66559))),
   by decide,rfl⟩

theorem exchange : 505 * 247 = 1919 * 65 := rfl
#print axioms other1361
#print axioms exchange
end ATCascade
