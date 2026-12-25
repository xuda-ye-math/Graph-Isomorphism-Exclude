module

public import Isomorphism.LogSquared.FrameRAM.LocalModelInherited

@[expose] public section

/-! # The natural vector and covector stabilizer tests on the paired position -/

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
open ModelPlay
abbrev vectors (u : Coupled) := u.choice.vectors
abbrev tests (u : Coupled) := transport u.vectors u.D.dual

namespace Visible
variable {u : α → Coupled} (h : Visible Γ u)
include h
theorem length : Num Γ (fun i => (u i).vectors.rows.length) := by
  have s := space h.choice.ready.rows.count (fun i => (u i).choice.pick.1) h.choice.data
  apply s.row_count.congr
  intro i
  rw [Format.size_eq]
  exact (CoordinatePlay.RowPoints.ready_count (u i).choice.correct).symm

theorem test (g : ∀ i, (u i).D.position) (x : ∀ i, (u i).D.space)
    (hg : Num Γ (fun i => Roster.rank (u i).labels (g i)))
    (hx : Num Γ (fun i => Roster.rank (u i).vectors (x i))) (b : Bool) :
    Num Γ (fun i => bit (stable ((u i).model.cover.matrix ((u i).D.second (g i))).val (x i) b)) := by
  apply (MatchPlay.matrixOfScan h.choice.ready (h.parts g hg).2 hx b).congr
  intro i
  let w := u i
  let y := w.D.second (g i)
  have e := congrArg (fun f : ℕ → ℕ → Bool → Prop =>
    f (Roster.rank w.right y) (Roster.rank w.vectors (x i)) b) w.choice.matrix
  exact congrArg bit (e.trans (propext (rankedAt w.right
    (fun a => (w.model.cover.matrix a).val) w.vectors y (x i) b)))

theorem formLength : Num Γ (fun i => (u i).tests.rows.length) :=
  h.length.congr fun i => (List.length_map (u i).D.dual).symm

theorem vector (g : ∀ i, (u i).D.position) (v : ∀ i, (u i).D.space)
    (hg : Num Γ (fun i => Roster.rank (u i).labels (g i)))
    (hv : Num Γ (fun i => Roster.rank (u i).vectors (v i))) :
    Num Γ (fun i => bit (g i ∈ (u i).D.action.vectors.stabilizer (v i))) :=
  (h.test g v hg hv false).congr fun i => congrArg bit
    (propext (fixedVector (u i).D (g i) (v i)).symm)

theorem form (g : ∀ i, (u i).D.position) (v : ∀ i, Dual (u i).D.model.field (u i).D.space)
    (hg : Num Γ (fun i => Roster.rank (u i).labels (g i)))
    (hv : Num Γ (fun i => Roster.rank (u i).tests (v i))) :
    Num Γ (fun i => bit (g i ∈ (Movement.dual (u i).D.action).vectors.stabilizer (v i))) := by
  let x := fun i => (u i).D.dual.symm (v i)
  have e (i) : (u i).D.dual (x i) = v i := (u i).D.dual.apply_symm_apply _
  have hx : Num Γ (fun i => Roster.rank (u i).vectors (x i)) :=
    hv.congr fun i => (congrArg (Roster.rank (u i).tests) (e i).symm).trans
      (transported (u i).vectors (u i).D.dual (x i))
  apply (h.test g x hg hx true).congr
  intro i
  exact congrArg bit ((propext (fixedForm (u i).D (g i) (x i)).symm).trans
    (congrArg (fun y => g i ∈ (Movement.dual (u i).D.action).vectors.stabilizer y) (e i)))

end Visible
end Coupled
end Local

end Node

end GI.LogSquared.FrameRAM
end
