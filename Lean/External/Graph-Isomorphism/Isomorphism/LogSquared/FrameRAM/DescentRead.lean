module

public import Isomorphism.LogSquared.FrameRAM.DescentStamp

@[expose] public section

/-! # A child can read its entire frame table and test the two stabilizers -/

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
open GI.LogSquared.Positions GI.Service
namespace Sheet
variable {b : Sheet} {x : b.Mark}

namespace Descent
variable (c : Descent x) {p : b.node.Model}

variable {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I} {x : ∀ i, (b i).Mark}
    {p : ∀ i, (b i).node.Model} (c : ∀ i, Descent (x i))
    {R : ∀ i, Model.Room (p i)} {D : ∀ i, (b i).node.Book (l i)}
    {w : ∀ i, (b i).Hit} {t : ∀ i, (b i).group} {ys : ∀ i, List (b i).node.Y}

open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead GI.LogSquared.Models
variable (board : Board Γ b l ys) (d : Book.Read Γ D)
include board d

set_option maxHeartbeats 500000 in
theorem read (view : Projected Γ D w x t (fun i => numbering (p i) (x i))) :
    Book.Read Γ (fun i => (c i).book (p i) (D i) (board.entry.distinct i)) := by
  refine ⟨(vectorTable c board d p).count,(formTable c board d p).count,?_,?_,?_⟩
  · intro β Δ e inc y hy
    let T := fun i => (c (e i)).book (p (e i)) (D (e i)) (board.entry.distinct (e i))
    have a := vectorTable (b := b ∘ e) (x := fun i => x (e i)) (fun i => c (e i))
      (board.pull inc) (d.pull inc) (fun i => p (e i))
    have r := Subtable.Read.rank a y hy
    have m := d.vector inc (fun i => (c (e i)).vector (p (e i)) (y i)) r
    apply locate (b := b ∘ e) (l := fun i => l (e i)) (board.entry.pull inc)
      (board.pull inc).mask (fun i => (T i).pos (y i).1) _ m
    intro i
    exact (congrArg Subtype.val ((T i).index (y i).1)).trans ((D (e i)).index _).symm
  · intro β Δ e inc y hy
    let T := fun i => (c (e i)).book (p (e i)) (D (e i)) (board.entry.distinct (e i))
    have a := formTable (b := b ∘ e) (x := fun i => x (e i)) (fun i => c (e i))
      (board.pull inc) (d.pull inc) (fun i => p (e i))
    have r := Subtable.Read.rank a y hy
    have m := d.form inc (fun i => (c (e i)).form (p (e i)) (y i)) r
    apply locate (b := b ∘ e) (l := fun i => l (e i)) (board.entry.pull inc)
      (board.pull inc).mask (fun i => (T i).pos (y i).1) _ m
    intro i
    exact (congrArg Subtype.val ((T i).index (y i).1)).trans ((D (e i)).index _).symm
  intro β Δ e inc y g hy hg
  have a := stamp (b := b ∘ e) (x := fun i => x (e i)) (fun i => c (e i))
    (board.pull inc) (d.pull inc) (fun i => p (e i)) y hy
  have u := (view.pull inc).lift (fun i => (c (e i)).inside (g i)) hg
  apply (d.fixed inc (fun i => (c (e i)).larger (p (e i)) (y i))
    (fun i => ((c (e i)).raise (D (e i)) (w (e i)) (p (e i)) (g i)).val.val) a u).congr
  intro i
  exact congrArg bit (propext ((c (e i)).row_iff (p (e i)) (D (e i)) (w (e i)) (y i) (g i)))

end Descent

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
