module

public import GIMachine.Window.LogSquared.Wrapper
public import GIReduce.Bound.LogSquared.HJ.Contract

@[expose] public section

/-!
# Numerical sizes at the two external ports

The list headers are covered by the weight. For individual entries
the extra bound comes from the permutation degree. Arbitrary intermediate
values of the solver never cross either port.
-/

namespace GI.Machine.ValueEntry

open Cited Lang

def Small (B : ℕ) (v : Val) : Prop := ∀ i ∈ v.cells, i ≤ v.wt + B

theorem Small.nat {k B : ℕ} (h : k ≤ B) : Small B (.nat k) := by
  simp only [Small,cells_nat,List.mem_cons,List.not_mem_nil,or_false]
  intro i hi
  rcases hi with rfl|rfl <;> omega

theorem mem_cellsList (l : List Val) (i : ℕ) (h : i ∈ Val.cellsList l) :
    ∃ v ∈ l, i ∈ v.cells := by
  induction l with
  | nil => simp at h
  | cons v l ih =>
    rw [cellsList_cons,List.mem_append] at h
    rcases h with h|h
    · exact ⟨v,by simp,h⟩
    obtain ⟨w,hw,hi⟩ := ih h
    exact ⟨w,List.mem_cons_of_mem _ hw,hi⟩

theorem Small.list {l : List Val} {B : ℕ} (h : ∀ v ∈ l, Small B v) : Small B (.list l) := by
  intro i hi
  have hw := (Val.list l).size_le_wt
  rw [size_eq_length,cells_list,List.length_append] at hw
  have hl := length_le_cellsList l
  simp only [List.length_cons,List.length_nil] at hw
  rw [cells_list,List.mem_append] at hi
  rcases hi with hi|hi
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;> omega
  obtain ⟨v,hv,hi⟩ := mem_cellsList l i hi
  exact (h v hv i hi).trans (Nat.add_le_add_right (wt_le_wt_list hv).le _)

theorem measure (l : List ℕ) (B : ℕ) (h : ∀ x ∈ l, x ≤ B) :
    (bits l).length ≤ l.length * (B+1) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := h x (by simp)
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [bits_cons,List.length_append,List.length_replicate,List.length_cons,Nat.succ_mul]
    omega

theorem Small.bound {v : Val} {B W : ℕ} (h : Small B v) (hw : v.wt ≤ W) (hb : B ≤ W) :
    (message v).length ≤ W*(2*W+1) :=
  (measure v.cells (2*W) (fun x hx => by have := h x hx; omega)).trans
    (Nat.mul_le_mul_right _ (v.size_le_wt.trans hw))

end GI.Machine.ValueEntry

namespace GI.Faithful.Window.HJ
open Cited Lang Machine.ValueEntry

variable {n : ℕ} {q : Task} {s : List (Perm q.n)}

theorem small_fun (f : Fin n → ℕ) (h : ∀ i, f i ≤ n+6) : Small (n+6) (encFun f) := by
  apply Small.list
  intro v hv
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
  exact Small.nat (h i)

theorem small_perm (g : Perm n) : Small (n+6) (encPerm g) :=
  small_fun (fun i => (g i).val) (by intro i; have := (g i).isLt; omega)

theorem small_group (l : List (Perm n)) : Small (n+6) (encGroup l) := by
  apply Small.list
  simp only [List.mem_cons,List.not_mem_nil, or_false]
  rintro _ (rfl|rfl)
  · exact Small.nat (by omega)
  apply Small.list
  intro v hv
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hv
  exact small_perm g

theorem small_request (q : Task) (s : List (Perm q.n)) :
    Small (q.n+6) (request q s) := by
  have he : Small (q.n+6) (.list []) := Small.list (by simp)
  apply Small.list
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl)
  · exact Small.nat (by unfold rank; omega)
  apply Small.list
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact Small.nat (by omega)
  · exact small_group s
  · exact small_fun _ (by intro; omega)
  · exact small_fun _ (by intro i; unfold src; cases q.mark i <;> simp)
  · exact small_fun _ (by intro i; unfold tgt src; cases q.mark (q.shift i) <;> simp)
  · exact he
  · exact he
  · exact Small.nat (Nat.zero_le _)
  · exact Small.nat (by omega)
  · exact Small.nat (by omega)

theorem small_reply (r : q.Reply) : Small (q.n+6) (wire q r) := by
  cases r with
  | none => exact Small.list (by simp)
  | some z =>
    apply Small.list
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl)
    · exact small_perm _
    · exact small_group _

end GI.Faithful.Window.HJ
