module

public import GIE.Simple.Diagonals

@[expose] public section

/-! # The permutation group induced by the stabilizer of a column -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.FiniteAlgebra.Transport GIE.Labels GI.LogSquared
open GI.LogSquared.QuotientChief GIE.Machine
open scoped Classical

open GI.RAM.First.Affine.Chart Equiv
open GIE.Tuples (Tuple rename)

variable {q : Gap} {u k : ℕ}
open GI.Tables.Label GI.Tables.Label.Columns
variable {T : Type} [Group T] {r : ℕ}

namespace Chart

variable [IsSimpleGroup T] [Group.IsPerfect T] (c : Chart q r T)
variable [DecidableEq T] (A : Alphabet T u)

theorem dest_mul (i : Fin r) (g h : q.R) :
    dest c A i (g*h) = dest c A (dest c A i g) h :=
  (Factors.parents _ _ A.nt).act_mul _ _ _

theorem dest_inv (i : Fin r) (g : q.R) :
    dest c A (dest c A i g) g⁻¹ = i := (Factors.parents _ _ A.nt).act_inv _ _

theorem move_inv (i : Fin r) (g : q.R) :
    move c A (dest c A i g) g⁻¹ = (move c A i g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← move_mul,mul_inv_cancel,move,spin,Factors.transport_one,map_one]

def localGroup (i : Fin r) : Subgroup (Perm (Fin u)) where
  carrier := {y | ∃ p ∈ q.P, dest c A i p = i ∧ move c A i p = y}
  one_mem' := ⟨1,q.P.one_mem,(Factors.parents _ _ A.nt).act_one _,by
    rw [move,spin,Factors.transport_one,map_one]⟩
  mul_mem' := by
    rintro _ _ ⟨v,hv,e,rfl⟩ ⟨w,hw,f,rfl⟩
    exact ⟨w*v,q.P.mul_mem hw hv,by rw [dest_mul,f,e],by rw [move_mul,f]⟩
  inv_mem' := by
    rintro _ ⟨v,hv,e,rfl⟩
    exact ⟨v⁻¹,q.P.inv_mem hv,by simpa only [e] using dest_inv c A i v,
      by simpa only [e] using move_inv c A i v⟩

def rep (i j : Fin r) : q.R :=
  if h : ∃ p ∈ q.P, dest c A i p = j then h.choose else 1

theorem local_move (i : Fin r) (g : q.R) (hg : g ∈ q.P) :
    ∃ z : localGroup c A i,
      move c A i g = move c A i (rep c A i (dest c A i g)) * z.val := by
  let j := dest c A i g
  let v := rep c A i j
  have a : v ∈ q.P ∧ dest c A i v = j := by
    have h : ∃ p ∈ q.P, dest c A i p = j := ⟨_,hg,rfl⟩
    unfold v rep
    rw [dite_eq_left h]
    exact h.choose_spec
  have e : dest c A i g = dest c A i v := a.2.symm
  have b : dest c A i (g*v⁻¹) = i := by rw [dest_mul,e,dest_inv]
  refine ⟨⟨_,g*v⁻¹,q.P.mul_mem hg (q.P.inv_mem a.1),b,rfl⟩,?_⟩
  change _ = move c A i v * move c A i (g*v⁻¹)
  rw [move_mul,e,move_inv,mul_inv_cancel_left]

end Chart

end GIE.Descent.Gap
