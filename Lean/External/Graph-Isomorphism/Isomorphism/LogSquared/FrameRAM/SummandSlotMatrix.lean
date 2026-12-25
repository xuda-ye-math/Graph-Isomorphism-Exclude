module

public import Isomorphism.LogSquared.FrameRAM.SummandSlotSearch
public import Isomorphism.LogSquared.CoordinateRAM.PointMatrixScan
public import Isomorphism.LogSquared.CoordinateRAM.PointVectorHit
public import Isomorphism.LogSquared.CoordinateRAM.PointLockDual

@[expose] public section

/-! # Identify the scanned table with both stabilizer tests in the native matrix group -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead
namespace Slot
open ModelPlay
variable (u : Slot)
abbrev vectors := u.model.vectors
theorem matrix : MatchPlay.scanMatrix u.deck = MatchPlay.coverTest u.model := by
  rw [MatchPlay.scanMatrix,u.hit]
  exact (MatchPlay.cover_test u.correct).symm

theorem rankedAt {G F I : Type} [Field F] [Fintype I] (t : CoverTable G)
    (A : G → Matrix I I F) (v : CoverTable (I → F)) (g : G) (x : I → F) (b : Bool) :
    ranked t.rows A v.rows (Roster.rank t g) (Roster.rank v x) b ↔ stable (A g) x b := by
  constructor
  · rintro ⟨i,hi,j,hj,h⟩
    have e : i = Roster.position t g := Fin.ext hi
    have f : j = Roster.position v x := Fin.ext hj
    rw [e,f,Roster.retrieve,Roster.retrieve] at h
    exact h
  intro h
  refine ⟨Roster.position t g,rfl,Roster.position v x,rfl,?_⟩
  rw [Roster.retrieve,Roster.retrieve]
  exact h

namespace Read
variable {u : α → Slot} (h : Read Γ u)
include h

theorem length : Num Γ (fun i => (u i).vectors.rows.length) := by
  have s := space h.ready.rows.count (fun i => (u i).pick.1) h.data
  apply s.row_count.congr
  intro i
  rw [Format.size_eq]
  exact (CoordinatePlay.RowPoints.ready_count (u i).correct).symm

theorem test (g : ∀ i, (u i).D.position) (x : ∀ i, (u i).D.space)
    (hg : Num Γ (fun i => Roster.rank (u i).labels (g i)))
    (hx : Num Γ (fun i => Roster.rank (u i).vectors (x i))) (b : Bool) :
    Num Γ (fun i => bit (stable ((u i).model.cover.matrix ((u i).D.second (g i))).val (x i) b)) := by
  apply (MatchPlay.matrixOfScan h.ready (h.parts g hg).2 hx b).congr
  intro i
  let w := u i
  let y := w.D.second (g i)
  have e := congrArg (fun f : ℕ → ℕ → Bool → Prop =>
    f (Roster.rank w.right y) (Roster.rank w.vectors (x i)) b) w.matrix
  exact congrArg bit (e.trans (propext (rankedAt w.right
    (fun a => (w.model.cover.matrix a).val) w.vectors y (x i) b)))

end Read
end Slot

end Summand

end Node

end GI.LogSquared.FrameRAM
end
