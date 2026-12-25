module

public import Isomorphism.LogSquared.FrameRAM.TrailRank

@[expose] public section

/-! # Induced listings of vectors and linear forms -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.LogSquared.Positions GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

namespace Trail
variable {r a : α → Node} {L : ∀ i, Ledger (r i)} {j : ∀ i, Trail (r i) (a i)}
namespace Indexed
variable (u : Indexed Γ L j)
include u
theorem vectorTable :
    Subtable.Read Γ (fun i => ⇑(j i).vec) (fun i => (L i).D.vec)
      (fun i => (j i).vec.injective) := by
  apply Subtable.read _ _ u.read.primal
  let k := fun i => (L i).D.vec.rows.length
  have inc : Inclusion Γ (Γ.bindFin k) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  let y := fun z : Σ i, Fin (k i) => (L z.1).D.vec.rows.get z.2
  have h := u.read.vector inc y ((Num.finIndex Γ k).congr fun z => (Roster.rank_at _ z.2).symm)
  apply (bit_not (u.mask inc (fun z => (L z.1).D.pos (y z).1) h)).congr
  intro z
  rw [Book.index,deleted_iff,not_not]
  exact congrArg bit (propext ((j z.1).vec_mem (y z)).symm)

theorem formTable :
    Subtable.Read Γ (fun i => ⇑(j i).dual) (fun i => (L i).D.dual)
      (fun i => (j i).dual.injective) := by
  apply Subtable.read _ _ u.read.dual
  let k := fun i => (L i).D.dual.rows.length
  have inc : Inclusion Γ (Γ.bindFin k) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  let y := fun z : Σ i, Fin (k i) => (L z.1).D.dual.rows.get z.2
  have h := u.read.form inc y ((Num.finIndex Γ k).congr fun z => (Roster.rank_at _ z.2).symm)
  apply (bit_not (u.mask inc (fun z => (L z.1).D.pos (y z).1) h)).congr
  intro z
  rw [Book.index,deleted_iff,not_not]
  exact congrArg bit (propext ((j z.1).dual_mem (y z)).symm)

end Indexed
end Trail

end Node

end GI.LogSquared.FrameRAM
end
