module

public import Isomorphism.LogSquared.FrameRAM.DescentBook

@[expose] public section

/-! # Filter the original tables by the known batch mask -/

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

theorem vectorTable (p : ∀ i, (b i).node.Model) :
    Subtable.Read Γ (fun i => (c i).vector (p i)) (fun i => (D i).vec)
      (fun i => (c i).vector_injective (p i)) := by
  apply Subtable.read _ _ d.primal
  let k := fun i => (D i).vec.rows.length
  have inc : Inclusion Γ (Γ.bindFin k) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  let y := fun z : Σ i, Fin (k i) => (D z.1).vec.rows.get z.2
  have h := d.vector inc y ((Num.finIndex Γ k).congr fun z => (Roster.rank_at _ z.2).symm)
  apply (bit_not (board.mask inc (fun z => (D z.1).pos (y z).1) h)).congr
  intro z
  rw [Book.index]
  exact congrArg bit (propext ((c z.1).vector_mem (p z.1) (y z)).symm)

theorem formTable (p : ∀ i, (b i).node.Model) :
    Subtable.Read Γ (fun i => (c i).form (p i)) (fun i => (D i).dual)
      (fun i => (c i).form_injective (p i)) := by
  apply Subtable.read _ _ d.dual
  let k := fun i => (D i).dual.rows.length
  have inc : Inclusion Γ (Γ.bindFin k) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  let y := fun z : Σ i, Fin (k i) => (D z.1).dual.rows.get z.2
  have h := d.form inc y ((Num.finIndex Γ k).congr fun z => (Roster.rank_at _ z.2).symm)
  apply (bit_not (board.mask inc (fun z => (D z.1).pos (y z).1) h)).congr
  intro z
  rw [Book.index]
  exact congrArg bit (propext ((c z.1).form_mem (p z.1) (y z)).symm)

end Descent

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
