module

public import Isomorphism.LogSquared.FrameRAM.MarkScan
public import Isomorphism.LogSquared.FrameRAM.SweepRows

@[expose] public section

/-! # Carry the same ordered marks through each restriction of the working group -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.LogSquared.Positions GI.RAM.First.Quartic.LabelScheme
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead GI.LogSquared.Models
open GI.LogSquared.FrameRAM.Marks

namespace Book
variable {v : Node} {s : List v.v.P.I} (D : v.Book s)
    (c : GeneratorCoset v.H) (K : Subgroup (v.ambient c)) (r : Seeds K)

def current : (v.current c).Book s := ⟨D.vec,D.dual,D.pos,D.index⟩

def tail : (v.tailNode c K r).Book s := ⟨D.vec,D.dual,D.pos,D.index⟩

theorem rowCurrent (x : v.axes.Frame) (g : v.ambient c) :
    g ∈ (v.current c).axes.row x ↔ g.val ∈ v.axes.row x := by
  erw [Named.row_eq,Named.row_eq,Subgroup.mem_inf,Subgroup.mem_inf,
    Tests.mem,Tests.mem,Tests.mem,Tests.mem]
  rfl

theorem rowTail (x : v.axes.Frame) (g : K) :
    g ∈ (v.tailNode c K r).axes.row x ↔ g.val.val ∈ v.axes.row x := by
  erw [Named.row_eq,Named.row_eq,Subgroup.mem_inf,Subgroup.mem_inf,
    Tests.mem,Tests.mem,Tests.mem,Tests.mem]
  rfl

variable {l : ∀ i, List (a i).v.P.I} {b : ∀ i, (a i).Book (l i)}
    (c : ∀ i, GeneratorCoset (a i).H)

theorem Read.current (h : Read Γ b) :
    Read Γ (fun i => (b i).current (c i)) := by
  refine ⟨h.primal,h.dual,?_,?_,?_⟩
  · intro β Δ e inc
    exact h.vector inc
  · intro β Δ e inc
    exact h.form inc
  intro β Δ e inc x g hx hg
  exact (h.fixed inc x (fun i => (g i).val) hx hg).congr fun i =>
    congrArg bit (propext (rowCurrent (v := a (e i)) (c (e i)) (x i) (g i)).symm)

theorem Read.tail (h : Read Γ b) (Q : ∀ i, Subgroup ((a i).ambient (c i)))
    (seeds : ∀ i, Seeds (Q i)) :
    Read Γ (fun i => (b i).tail (c i) (Q i) (seeds i)) := by
  refine ⟨h.primal,h.dual,?_,?_,?_⟩
  · intro β Δ e inc
    exact h.vector inc
  · intro β Δ e inc
    exact h.form inc
  intro β Δ e inc x g hx hg
  exact (h.fixed inc x (fun i => (g i).val.val) hx hg).congr fun i =>
    congrArg bit (propext (rowTail (v := a (e i)) (c (e i)) (Q (e i)) (seeds (e i))
      (x i) (g i)).symm)

end Book

end Node

end GI.LogSquared.FrameRAM
end
