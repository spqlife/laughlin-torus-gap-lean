import Gap.Quick

namespace Gap

lemma lookupPhi_eq (D a i : ℕ) :
    lookupPhi D a i = (values D a)[i]?.getD 0 := by
  unfold lookupPhi forceIndex values
  rw [List.getElem?_toArray, List.getElem?_map]
  by_cases hi : i < 196
  · rw [List.getElem?_range hi]
    simp [hi]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi)]
    simp [hi]

lemma quickTerm_eq (D a b t : ℕ) (x y : Index) :
    quickTerm D (lookupPhi D a) (lookupPhi D b) t x y =
    contract D (values D a) (values D b) t x y := by
  simp only [quickTerm, lookupPhi_eq, contract]

theorem quick_eq (D a b : ℕ) : quick D a b = rebuilt D a b := by
  simp only [quick, rebuilt, funext (quickTerm_eq D a b _ _)]

theorem quickBlock_eq (D : ℕ) : quickBlock D = compD D := by
  simp only [quickBlock, compD, quick_eq]

#print axioms quickBlock_eq
end Gap
