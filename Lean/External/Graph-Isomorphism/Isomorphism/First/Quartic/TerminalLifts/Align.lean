module

public import Isomorphism.First.Quartic.Terminal.Cluster
public import Isomorphism.First.Caller.Align.Exact

@[expose] public section

/-!
# Aligning two named clusters from their shared header

The terminal header carries the two generator actions, the parent
indices and a reserve. Rearranging these fields and the padded matrix
produces exactly the input of the existing alignment machine.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.TerminalLifts

open GI.RAM GI.RAM.First.Labels GI.RAM.Formula GI.Tables Terminal

def job (C : Cluster) := Layers.Align.bundle C.T.D.S.base C.T.p.layer C.a C.b C.T.padded

def raw (A : Matched) :=
  First.Blocks.raw A.C.T.D.S.base A.C.T.p.layer A.C.a A.C.T.padded A.z.rep

theorem unpack {α : Type} {Γ : Context α} {C : α → Cluster}
    (h : Word Γ (fun i => (C i).input)) :
    Num Γ (fun i => (C i).T.W) ∧ Word Γ (fun i => (job (C i)).wire) := by
  unfold Cluster.input at h
  obtain ⟨b,h⟩ := readNat h
  obtain ⟨a,h⟩ := readNat h
  unfold TerminalInput.full at h
  obtain ⟨header,matrix⟩ := readPair h
  unfold TerminalInput.header at header
  obtain ⟨w,h⟩ := readNat (readPair header).2
  unfold First.Quartic.Restriction.shared at h
  obtain ⟨p,h⟩ := readNat h
  obtain ⟨n,h⟩ := readNat h
  obtain ⟨m,h⟩ := readNat h
  obtain ⟨labels,h⟩ := readPair h
  obtain ⟨lo,hi⟩ := readPair h
  have top := p.put.append (m.put.append hi)
  have legend := m.put.append labels
  have table := p.put.append (n.put.append (lo.append matrix))
  refine ⟨w,(a.put.append (b.put.append (top.append (legend.append table)))).congr ?_⟩
  intro i
  dsimp only [job]
  rw [Layers.Align.wire_eq]
  rfl

theorem reachable : Transform Cluster.input (fun q => [q.reachable]) := by
  intro α Γ e h
  have out := First.Align.Bundle.output_word (z := job ∘ e) (unpack (C := e) h).2
  refine (out.iteTop (Word.bit _ true) (Word.bit _ false)).congr (fun i => ?_)
  have flag : (job (e i)).output.headD false = (e i).reachable := by
    rw [job,Layers.Align.output_wire,alignOutput,Cluster.reachable,Cluster.transport]
    cases transporter (e i).T.D.S.base (e i).T.p.outer (e i).a (e i).b <;> rfl
  refine (congrArg (fun v : Bool => if v then [true] else [false]) flag).trans ?_
  change _ = [(e i).reachable]
  cases (e i).reachable <;> rfl

theorem aligned {α : Type} {Γ : Context α} {A : α → Matched}
    (h : Word Γ (fun i => (A i).input)) :
    Num Γ (fun i => (A i).C.T.W) ∧ Word Γ (fun i => (raw (A i)).encode) := by
  obtain ⟨w,hp⟩ := unpack (C := fun i => (A i).C) h
  have out := First.Align.Bundle.output_word (z := fun i => job (A i).C) hp
  refine ⟨w,(out.drop (Num.const _ 1)).congr (fun i => ?_)⟩
  dsimp only [job]
  have he := (A i).aligned
  unfold Cluster.transport at he
  rw [Layers.Align.output_wire,alignOutput,he]
  rfl

end GI.Graph.FirstPlans.Frame.Layers.Active.TerminalLifts
