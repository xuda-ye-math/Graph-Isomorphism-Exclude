module

public import GITheory.LogSquared.Positions.LockedRow
public import GITheory.LogSquared.Positions.Rows

@[expose] public section

/-!
# Transport vector and dual marks together under the right action
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Mixed
open GI.FiniteAlgebra
variable {T I Q : Type} [Group T] [Group Q] (A : Named T I) (f : T →* Q)

def shifted (z : T) (x : A.Frame) : A.Frame :=
  (x.1.map (fun v => ⟨v.1,(A.action v.1).act z v.2⟩),
   x.2.map (fun v => ⟨v.1,(Movement.dual (A.action v.1)).act z v.2⟩))

theorem shifted_length (z : T) (x : A.Frame) :
    A.length (shifted A z x) = A.length x := by simp [shifted,Named.length]

theorem undo {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (a : LinearRight F T V) (z g : T) (v : V)
    (h : a.act g (a.act z v) = a.act z v) :
    a.act (z*g*z⁻¹) v = v := by
  rw [a.act_mul,a.act_mul,h,← a.act_mul,mul_inv_cancel,a.act_one]

theorem return_row (z g : T) (x : A.Frame) (h : g ∈ A.row (shifted A z x)) :
    z*g*z⁻¹ ∈ A.row x := by
  rw [A.row_eq,Subgroup.mem_inf,Tests.mem,Tests.mem] at h ⊢
  constructor
  · intro v hv
    exact undo (A.action v.1) z g v.2 (h.1 _ (List.mem_map_of_mem hv))
  intro v hv
  exact undo (Movement.dual (A.action v.1)) z g v.2 (h.2 _ (List.mem_map_of_mem hv))

theorem return_test (z g : T) (x : A.Frame) (j : Option I)
    (h : g ∈ testRow A f (shifted A z x) j) : z*g*z⁻¹ ∈ testRow A f x j := by
  have hl (hg : g ∈ locked A f (shifted A z x)) : z*g*z⁻¹ ∈ locked A f x :=
    ⟨return_row A z g x hg.1,Subgroup.Normal.conj_mem (H := f.ker) g hg.2 z⟩
  cases j with
  | none => exact hl h
  | some i => exact ⟨hl h.1,Subgroup.Normal.conj_mem (H := kernel A i) g h.2 z⟩

end Mixed

end GI.LogSquared.Positions
end

