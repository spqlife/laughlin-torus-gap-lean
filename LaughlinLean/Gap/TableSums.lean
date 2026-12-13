import Gap.AuxWeights
namespace Gap.Torus.Period
noncomputable section
open Gap.Fock MeasureTheory Real Filter Topology Finset
open scoped ComplexConjugate
namespace SymFour

variable {α ι : Type*}
def ls (l : List α) (f : α → ℝ) := (l.map f).sum
lemma ls_congr {l : List α} {f g : α → ℝ} (h : ∀ a ∈ l, f a = g a) : ls l f = ls l g := by
  rw [ls,ls,List.map_congr_left h]
lemma ls_add (l : List α) (f g : α → ℝ) :
    ls l (fun a => f a + g a) = ls l f + ls l g := by
  induction l with
  | nil => simp [ls]
  | cons a l ih =>
    simp only [ls,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring
lemma ls_mul (l : List α) (f : α → ℝ) (c : ℝ) :
    ls l f * c = ls l (fun a => f a * c) := by
  exact (List.sum_map_mul_right ..).symm
lemma mul_ls (l : List α) (f : α → ℝ) (c : ℝ) :
    c * ls l f = ls l (fun a => c * f a) := by
  exact (List.sum_map_mul_left ..).symm
lemma ls_div (l : List α) (f : α → ℝ) (c : ℝ) :
    ls l f / c = ls l (fun a => f a / c) := by simp only [div_eq_mul_inv,ls_mul]
lemma sum_ls (l : List α) (s : Finset ι) (f : ι → α → ℝ) :
    (∑ i ∈ s, ls l (f i)) = ls l (fun a => ∑ i ∈ s, f i a) := by
  induction l with
  | nil => simp [ls]
  | cons a l ih =>
    simp only [ls,List.map_cons,List.sum_cons,sum_add_distrib] at ih ⊢
    rw [ih]

lemma ls_get (l : List α) (f : α → ℝ) :
    ls l f = ∑ i : Fin l.length, f (l.get i) := by
  have h := List.map_ofFn l.get f
  rw [List.ofFn_get] at h
  rw [ls,h,List.sum_ofFn]
  rfl
lemma ls_range (n) (f : ℕ → ℝ) : ls (List.range n) f = ∑ i ∈ range n, f i := by
  rw [ls,← List.sum_toFinset f List.nodup_range,show (List.range n).toFinset = range n by ext; simp]

lemma ls_int (l : List α) (f : α → ℤ) : ((l.map f).sum:ℝ) = ls l (fun a => (f a:ℝ)) := by
  simp only [Int.cast_list_sum,List.map_map,Function.comp_def,ls]
lemma index_id (t) (i : Fin (inds t).length) :
    ((inds t).get i).id = i.val+1 := by
  simp only [List.get_eq_getElem,inds,List.getElem_map,List.getElem_zipIdx,zero_add]

lemma entry_symm (A : Tab) (a b) : entry A a b = entry A b a := by
  rw [entry,entry,min_comm a b,max_comm a b]
variable {P : Period} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
def extendVec (t) (u : C(P.Cell,E)) (v : Index → C(P.Cell,E)) :
    Fin ((inds t).length+1) → C(P.Cell,E) :=
  Fin.cases u (fun i => v ((inds t).get i))

lemma table_split (t) (u : C(P.Cell,E)) (v : Index → C(P.Cell,E)) :
    Gap.pairing (raw t) (cellGram (extendVec t u v)) / scale =
      (entry (raw t) 0 0:ℝ) / scale * dotR u u +
      ls (inds t) (fun a => 2 * (entry (raw t) a.id 0:ℝ) / scale * dotR u (v a) +
        ls (inds t) (fun b => (entry (raw t) a.id b.id:ℝ) / scale * dotR (v a) (v b))) := by
  simp only [Gap.pairing,Fin.sum_univ_succ,extendVec,Fin.cases_zero,Fin.cases_succ,Fin.val_zero,
    Fin.val_succ,ls_get,index_id,add_div,sum_div,sum_add_distrib]
  simp only [dotR,ip,cellGram,extendVec,Fin.cases_zero,Fin.cases_succ]
  have hs (a) := dotR_symm (v a) u
  simp only [dotR,ip] at hs
  simp only [hs,entry_symm (raw t) 0 _,two_mul,add_div,add_mul,sum_add_distrib,← div_mul_eq_mul_div]
  ring
#print axioms table_split
end SymFour
end
end Gap.Torus.Period
