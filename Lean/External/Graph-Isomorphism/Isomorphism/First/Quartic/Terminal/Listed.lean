module

public import Isomorphism.First.Quartic.Terminal.Cluster
public import Isomorphism.First.Quartic.Terminal.Build
public import Isomorphism.First.Quartic.LabelCells.Impose

@[expose] public section

/-!
# Listed comparison of two aligned clusters

The size and the selected cells of each local lift are supplied by
formulas on the input word. All nonlocal requests are the ordered
requests of the imposed cells. The final gather is a local computation.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Terminal

open GI.RAM GI.RAM.First.Labels GI.RAM.Formula GI.Tables

variable {α : Type} {Γ : Context α}

theorem readCluster {C : α → Cluster} (h : Word Γ (fun i => (C i).input)) :
    Word Γ (fun i => (C i).T.D.header) ∧ Num Γ (fun i => (C i).T.D.B.p) := by
  have hh := (readPair (readNat (readNat h).2).2).1
  have hd := (readPair hh).1
  exact ⟨hd,(LabelCells.read_header (D := fun i => (C i).T.D) hd).1⟩

namespace Choice

variable (q : Choice)

def call := q.A.C.T.D.S.impose q.A.C.T.D.B.r q.A.C.T.D.B.t q.A.C.T.D.B.hd q.selected

theorem run (select : Transform input output) :
    Run (fun q : Choice => q.A.C.T.D.B) input
      (fun q => q.A.C.T.D.wire (q.call.run q.A.C.T.D.B.f))
      (fun q => q.call.requests q.A.C.T.D.B.f) := by
  apply (LabelCells.impose (fun q : Choice => q.A.C.T.D) selected
    (fun q => q.A.small q.j)).after
  intro α Γ e h
  have hd := (readCluster (C := fun i => (e i).A.C) (readNat h).2).1
  exact writePair hd (select e h)

end Choice

namespace Matched

variable (A : Matched)

def trial (j : Fin A.lifts.length) :=
  A.C.T.D.S.impose A.C.T.D.B.r A.C.T.D.B.t A.C.T.D.B.hd (A.selected j)

def task := A.C.T.D.S.gather A.trial

theorem task_eq :
    A.C.task =
      .charge (A.C.T.p.alignmentUnits A.C.T.D.B.p *
        A.C.T.D.B.t.measure A.C.T.D.B.R ^ A.C.T.D.B.r.operation)
        (.charge (A.C.T.p.scanUnits A.C.T.D.S A.C.a *
          A.C.T.D.B.t.measure A.C.T.D.B.R ^ A.C.T.D.B.r.operation) A.task) := by
  have h := A.aligned
  unfold Cluster.transport at h
  rw [Cluster.task,Label.Point.pair,h]
  dsimp only
  rw [Fixed.Quartic.local_listed _ _ _ _ _ A.C.T.listed]
  rfl

theorem run (count : Transform input (fun A => Codec.nat.put A.lifts.length))
    (select : Transform Choice.input Choice.output) :
    Run (fun A : Matched => A.C.T.D.B) input
      (fun A => A.C.T.D.wire (A.C.task.run A.C.T.D.B.f))
      (fun A => A.C.task.requests A.C.T.D.B.f) := by
  have h : Transform input (fun A => Codec.nat.put A.C.T.D.B.p) :=
    fun e hw => (readCluster (C := fun i => (e i).C) hw).2.put
  have each := (Choice.run select).pull (fun a : Σ A : Matched, Fin A.lifts.length =>
    ⟨a.1,a.2⟩)
  have g := collect (fun A : Matched => A.C.T.D) (m := fun A => A.lifts.length)
    trial input h count each
  refine g.congr (fun _ => rfl) ?_ ?_
  · intro A
    rw [A.task_eq]
    rfl
  · intro A
    rw [A.task_eq]
    rfl

end Matched

end GI.Graph.FirstPlans.Frame.Layers.Active.Terminal
