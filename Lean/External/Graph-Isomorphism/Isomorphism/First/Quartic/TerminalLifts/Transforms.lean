module

public import Isomorphism.First.Quartic.TerminalLifts.Align
public import GIMachine.First.Quartic.TerminalLifts.Source
public import GIMachine.First.Quartic.TerminalLifts.Select

@[expose] public section

/-!
# Terminal cluster transformations

The machine reads a cluster pair from the padded grid. In the positive
branch it computes the image order and the ordered lift columns using
only the reserve in the shared header. The final input also gives one
valid index into that list.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.TerminalLifts

open GI.RAM GI.RAM.First.Labels GI.RAM.Formula GI.Tables Terminal
open GI.RAM.First.Quartic.TerminalLifts (source_word selection_word selection_eq)

def source (A : Matched) :=
  First.Listed.source A.C.T.D.S.base A.C.T.p.layer A.C.a A.C.T.padded A.z.rep A.lifts

theorem computed {α : Type} {Γ : Context α} {A : α → Matched}
    (h : Word Γ (fun i => (A i).input)) :
    Num Γ (fun i => (A i).lifts.length) ∧ Word Γ (fun i => source (A i)) := by
  obtain ⟨w,r⟩ := aligned (A := A) h
  exact source_word (G := fun i => (A i).C.T.D.H) (d := fun i => (A i).C.T.D.B.d)
    (s := fun i => (A i).C.T.D.B.p) (n := fun i => (A i).C.T.p.size)
    (m := fun i => (A i).C.T.p.clusters)
    (ρ := fun i => (A i).C.T.p.action) (σ := fun i => (A i).C.T.p.outer)
    (fun i => (A i).C.T.D.S.base) (fun i => (A i).C.T.p.layer) (fun i => (A i).C.a)
    (fun i => (A i).C.T.padded) (fun i => (A i).z.rep) w (fun i => (A i).length) r

theorem count : Transform Matched.input (fun q => Codec.nat.put q.lifts.length) := by
  intro α Γ e h
  exact (computed (A := e) h).1.put

theorem choice : Transform Choice.input Choice.output := by
  intro α Γ e h
  unfold Choice.input at h
  obtain ⟨j,h⟩ := readNat h
  have hw := (computed (A := fun i => (e i).A) h).2
  refine (selection_word hw j).congr (fun i => ?_)
  let A := (e i).A
  exact selection_eq A.C.T.D.S.base A.C.T.p.layer A.C.a A.C.T.padded
    A.z.rep A.lifts (e i).j

end GI.Graph.FirstPlans.Frame.Layers.Active.TerminalLifts
