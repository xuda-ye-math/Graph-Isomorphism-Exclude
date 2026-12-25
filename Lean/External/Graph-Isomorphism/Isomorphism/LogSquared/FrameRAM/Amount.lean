module

public import Isomorphism.LogSquared.FrameRAM.Sites

@[expose] public section

/-! # Read the exact threshold without expanding the group order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Meter

theorem root_count (n : ℕ) :
    (∑ i ∈ Finset.range n, if (i+1)*(i+1) ≤ n then 1 else 0) = n.sqrt := by
  rw [← Finset.sum_filter]
  have he : {i ∈ Finset.range n | (i+1)*(i+1) ≤ n} = Finset.range n.sqrt := by
    ext i
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range,← Nat.le_sqrt]
    have h := Nat.sqrt_le_self n
    omega
  rw [he]
  simp

variable {m n : α → ℕ}

theorem root (h : Num Γ n) : Num Γ (fun i => (n i).sqrt) := by
  have u := (Num.index Γ).add (Num.const _ 1)
  exact (Num.sum' h ((u.mul u).iteLe h.lift (Num.const _ 1)
    (Num.const _ 0))).congr (fun _ => root_count _)

theorem maximum (x : Num Γ m) (y : Num Γ n) :
    Num Γ (fun i => max (m i) (n i)) := by
  apply (x.iteLe y y x).congr
  intro i
  split
  · exact (max_eq_right ‹_›).symm
  · exact (max_eq_left (Nat.le_of_not_ge ‹_›)).symm

theorem threshold {e : α → ℕ} (x : Num Γ m) (y : Num Γ n) (z : Num Γ e) :
    Num Γ (fun i => FrameTree.cutoff (m i) (n i) (e i)) :=
  maximum ((Num.const Γ 2).mul z) ((root (x.mul y)).add (Num.const Γ 1))

end Meter

end GI.LogSquared.FrameRAM
end
