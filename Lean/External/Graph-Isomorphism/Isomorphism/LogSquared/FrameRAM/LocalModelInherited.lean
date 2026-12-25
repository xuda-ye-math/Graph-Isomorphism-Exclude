module

public import Isomorphism.LogSquared.FrameRAM.LocalModelLaw

@[expose] public section

/-! # The inherited action on the fiber product of displayed covers -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.LogSquared.Wide.Wire GI.Service DualAxis
open GI.Vector.Homogeneous.Split.Atoms GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup Summand.Slot
namespace Coupled
def inherited (u : Coupled) : Space where
  G := u.D.position
  F := u.base.F
  V := u.base.V
  act := u.base.act.comp u.D.first
  labels := u.labels
  vectors := u.base.vectors

namespace Visible
variable {u : α → Coupled} (h : Visible Γ u)
include h

theorem inherited :
    Paired Γ (a := fun i => (u i).inherited) (fun i => (u i).forms) := by
  refine ⟨⟨h.total,h.base.degree,?_,?_,?_,?_⟩,h.base.length,?_⟩
  · intro β Δ e inc
    exact (h.pull inc).law
  · intro β Δ e inc
    exact h.base.plus inc
  · intro β Δ e inc
    exact h.base.line inc
  · intro β Δ e inc g hg
    exact h.base.image inc (fun i => (u (e i)).D.first (g i)) ((h.pull inc).parts g hg).1
  · intro β Δ e inc
    exact h.base.vanishes inc

theorem identify (x : ∀ i, (u i).D.position)
    (hx : Num Γ (fun i => Roster.rank (u i).left ((u i).D.first (x i))))
    (hy : Num Γ (fun i => Roster.rank (u i).right ((u i).D.second (x i)))) :
    Label Γ (a := fun i => (u i).inherited) x := by
  let n := fun i => (u i).size
  let z := fun i => (u i).labels
  have q := (h.extend n).parts (fun j => (z j.1).rows.get j.2) (numbered _)
  apply row (L := z) (b := x) h.total
  apply (bit_and (bit_eq_num (hx.liftFin n) q.1) (bit_eq_num (hy.liftFin n) q.2)).congr
  intro i
  exact congrArg bit (propext ((and_congr (Roster.rank_inj _).eq_iff
    (Roster.rank_inj _).eq_iff).trans ((u i.1).eq_iff _ _)))

end Visible
end Coupled
end Local

end Node

end GI.LogSquared.FrameRAM
end
