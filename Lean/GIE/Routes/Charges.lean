module

public import GIE.Density.Thick

@[expose] public section

/-! # Remember the initial vertex of every edge outside a single bag -/

noncomputable section
namespace GIE.Routes

open Finset GIE.Flow GIE.Packing GIE.Density
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B D U : Finset V} {x y z : V}
variable {M : Finset (Finset V)}

def free (M : Finset (Finset V)) (x y : V) := ∃ A ∈ M, x ∈ A ∧ y ∈ A

def charges (M : Finset (Finset V)) : {x y : V} → G.Walk x y → List V
  | _,_,.nil => []
  | x,_,.cons (v := z) _ p =>
    if free M x z then charges M p else x :: charges M p

theorem charges_append (M : Finset (Finset V)) (p : G.Walk x y) (r : G.Walk y z) :
    charges M (p.append r) = charges M p ++ charges M r := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [SimpleGraph.Walk.cons_append,charges,ih]
    split <;> rfl

theorem internal (a : A ∈ M) (p : G.Walk x y) (h : ∀ z ∈ p.support, z ∈ A) :
    charges M p = [] := by
  induction p with
  | nil => rfl
  | @cons u v w e p ih =>
    have s (z) (k : z ∈ p.support) := h z (List.mem_cons_of_mem _ k)
    have t : free M u v := ⟨A,a,h _ (List.mem_cons_self ..),s _ p.start_mem_support⟩
    rw [charges,ite_eq_left t,ih s]

theorem first (w : Bags G U M) (a : D ∈ M) (u : x ∈ D) (v : y ∉ D) (p : G.Walk x y) :
    ∃ z ∈ D, ∃ l, charges M p = z :: l := by
  induction p with
  | nil => exact (v u).elim
  | @cons r s j e p ih =>
    rw [charges]
    split
    · next h =>
      obtain ⟨B,b,g,f⟩ := h
      obtain rfl := w.unique a b u g
      exact ih f v
    · exact ⟨_,u,_,rfl⟩

theorem last (w : Bags G U M) (a : D ∈ M) (u : y ∈ D) (v : z ∉ D)
    (p : G.Walk x y) (r : G.Walk y z) :
    (charges M p).length < (charges M (p.append r)).length ∧
    ((charges M (p.append r)).length ≤ (charges M p).length+1 →
      ∃ i ∈ D, (charges M (p.append r)).getLast? = some i) := by
  obtain ⟨i,b,l,h⟩ := first w a u v r
  rw [charges_append,h,List.length_append,List.length_cons]
  refine ⟨by omega,fun e => ⟨_,b,?_⟩⟩
  rw [List.eq_nil_of_length_eq_zero (show l.length = 0 by omega)]
  exact List.getLast?_concat

end GIE.Routes
