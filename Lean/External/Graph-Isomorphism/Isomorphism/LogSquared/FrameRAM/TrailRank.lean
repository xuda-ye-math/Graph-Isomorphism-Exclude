module

public import Isomorphism.LogSquared.FrameRAM.TrailLedger

@[expose] public section

/-! # Recovering local ranks from the surviving root indices -/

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

theorem table :
    Subtable.Read Γ (fun i => ⇑(j i).site) (fun i => (L i).sites)
      (fun i => (j i).site.injective) := by
  apply Subtable.read _ _ u.entry.count
  let k := fun i => (L i).order.length
  have inc : Inclusion Γ (Γ.bindFin k) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply (bit_not (u.mask inc Sigma.snd (Num.finIndex Γ k))).congr
  intro z
  exact congrArg bit (propext (by rw [deleted_iff,not_not]; rfl))

theorem previous (y : ∀ i, Fin ((j i).rows (L i)).length)
    (hy : Num Γ (fun i => (y i).val)) :
    Num Γ (fun i => ((j i).old (L i) (y i)).val) :=
  Subtable.Read.rank u.table (fun i => ((j i).rows (L i)).get (y i))
    (hy.congr fun _ => (Roster.rank_at _ _).symm)

theorem locate (x : ∀ i, (a i).v.P.I)
    (hx : Num Γ (fun i => ((L i).D.pos ((j i).site (x i))).val)) :
    Num Γ (fun i => (((j i).book (L i)).pos (x i)).val) := by
  let n := fun i => ((j i).rows (L i)).length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have test := bit_eq_num ((u.pull inc).previous Sigma.snd (Num.finIndex Γ n)) (hx.liftFin n)
  apply firstFin (p := fun i t => ((j i).old (L i) t).val =
    ((L i).D.pos ((j i).site (x i))).val) u.table.count test
  · intro i
    apply congrArg Fin.val
    apply (L i).nd.get_inj_iff.mp
    rw [index,Book.index,Book.index]
  intro i t lt he
  apply lt.ne
  apply congrArg Fin.val
  apply ((j i).slots (L i)).unique.get_inj_iff.mp
  apply (j i).site.injective
  exact ((j i).index (L i) t).symm.trans
    ((congrArg (L i).order.get (Fin.ext he)).trans
      (((L i).D.index _).trans (congrArg (j i).site (((j i).book (L i)).index _).symm)))
end Indexed
end Trail

end Node

end GI.LogSquared.FrameRAM
end
