module

public import Isomorphism.First.Quartic.Terminal.Matrix
public import Isomorphism.First.Quartic.Terminal.Cluster
public import Isomorphism.First.Quartic.Terminal.Frontier

@[expose] public section

/-!
# Connecting the cluster matrix to the subset table

The matrix is built in row-major order, then paired with the header
expected by the subset solver. The bound on the number of target subsets
is read from the original scale field.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Terminal.TerminalInput

open GI.RAM GI.RAM.First.Labels GI.RAM.Formula GI.Tables

variable (T : TerminalInput)

def call := T.p.pair T.D.S T.D.B.r T.D.B.t T.D.B.hd T.padded

def clusters := T.p.clusterTable T.D.S T.D.B.r T.D.B.t T.D.B.hd T.padded

def board : Board where
  D := T.D
  m := T.p.clusters
  W := T.W
  room := T.bounded.subsets
  c := T.clusters.run T.D.B.f
  small := T.p.cluster_small T.D.S T.D.B.r T.D.B.t T.D.B.hd T.padded T.D.B.f

theorem readHeader {α : Type} {Γ : Context α} {t : α → TerminalInput}
    (h : Word Γ (fun i => (t i).header)) :
    Word Γ (fun i => (t i).D.header) ∧ Num Γ (fun i => (t i).W) ∧
      Num Γ (fun i => (t i).p.clusters) := by
  obtain ⟨hd,h⟩ := readPair h
  obtain ⟨hw,h⟩ := readNat h
  exact ⟨hd,hw,(readNat (readNat (readNat h).2).2).1⟩

theorem count : Transform full (fun T => Codec.nat.put T.p.clusters) := by
  intro α Γ e h
  exact (readHeader (t := e) (readPair h).1).2.2.put

theorem pack : Transform (fun T : TerminalInput =>
    pair T.header (grid T.D (T.clusters.run T.D.B.f))) (fun T => T.board.base) := by
  intro α Γ e h
  obtain ⟨hh,hc⟩ := readPair h
  obtain ⟨hd,hw,hm⟩ := readHeader (t := e) hh
  exact writePair hd (hm.put.append (hw.put.append hc))

theorem fill (h : Run (fun C : Cluster => C.T.D.B) Cluster.input
    (fun C => C.T.D.wire (C.task.run C.T.D.B.f))
    (fun C => C.task.requests C.T.D.B.f)) :
    Run (fun T : TerminalInput => T.D.B) full (fun T => T.board.base)
      (fun T => T.clusters.requests T.D.B.f) := by
  let m := fun T : TerminalInput => T.p.clusters
  have each := h.pull (fun a : GridIndex m => ⟨a.1.1,a.1.2,a.2⟩)
  have g := matrix D m call full count each
  refine ((g.withSuffix header).after (x := full) ?_).before pack
  intro α Γ e hw
  exact writePair (readPair hw).1 hw

theorem complete (h : Run (fun T : TerminalInput => T.D.B) full (fun T => T.board.base)
    (fun T => T.clusters.requests T.D.B.f))
    (pad : Transform input (fun T => grid T.D T.padded)) :
    Executes := by
  have prep : Transform input full := by
    intro α Γ e hw
    exact writePair (readPair hw).1 (pad e hw)
  have f := Board.run.pull board
  exact ((h.after prep).seq f).congr (fun _ => rfl)
    (fun T => by rw [output,task,Label.Point.solve,Query.run,Query.run_bind]; rfl)
    (fun T => by rw [log,task,Label.Point.solve,Query.requests,Query.requests_bind]; rfl)

end GI.Graph.FirstPlans.Frame.Layers.Active.Terminal.TerminalInput
