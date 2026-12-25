module

public import Isomorphism.LogSquared.FrameRAM.DescentTables
public import Isomorphism.LogSquared.FrameRAM.DescentRow

@[expose] public section

/-! # Lift the ordered pair of lists into the larger alphabet -/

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

theorem stamp (p : ∀ i, (b i).node.Model) (y : ∀ i, ((c i).child (p i)).axes.Frame)
    (hy : Word Γ (fun i => ((c i).book (p i) (D i) (board.entry.distinct i)).stamp (y i))) :
    Word Γ (fun i => (D i).stamp ((c i).larger (p i) (y i))) := by
  let a := fun i => (c i).book (p i) (D i) (board.entry.distinct i)
  obtain ⟨r,t⟩ := Roster.halves (v := fun i => (a i).vec)
    (f := fun i => (a i).dual) (x := y) hy
  have v := Subtable.Read.translate (vectorTable c board d p) (fun i => (y i).1) r
  have u := Subtable.Read.translate (formTable c board d p) (fun i => (y i).2) t
  exact v.append u

end Descent

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
