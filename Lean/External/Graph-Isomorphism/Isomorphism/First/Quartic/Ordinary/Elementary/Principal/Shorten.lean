module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Pull

@[expose] public section

/-!
# Compressing the exact ordered generator list of the principal answer
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype


namespace Source

variable (s : Source)

abbrev shortened (c : s.Answer) := (compress s.N c).data

theorem compress_list (l : List s.N.G) :
    compressGenerators (l.map (Jobs.cover s.N)) =
      (compressWith (Sift.fastMember s.N.π s.N.points) l).map (Jobs.cover s.N) :=
  GI.RAM.Window.compress_map (Jobs.cover s.N) s.view.faithful
    (Sift.fastMember_correct _ s.N.faithful _ s.N.full) groupMember_spec l

abbrev conclusion (b : s.Probe) (v : s.ChartCoset) (c : s.ChartAnswer) :=
  s.shortened (s.pulled b ((s.question v).restore s.theta (s.shifts v) c))

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h


theorem shorten (c : ∀ i, (u i).Answer)
    (hc : Word Γ (fun i => Jobs.vectorReply (u i).N (c i))) :
    Word Γ (fun i => Jobs.vectorReply (u i).N ((u i).shortened (c i))) := by
  obtain ⟨hl,hy⟩ := Response.parts (fun i => Jobs.cover (u i).N) c h.leaf.degree hc
  have hd := hl.compressed h.leaf.degree
  apply (hc.iteTop ((Word.bit Γ true).append (Word.append hd hy)) (Word.bit Γ false)).congr
  intro i
  dsimp only
  cases c i with
  | none => rfl
  | some z =>
    dsimp only [Option.getD]
    rw [(u i).compress_list]
    rfl

end Fields

namespace Cells

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}
    {w : ∀ i, (u i).Grid} (h : Cells Γ u w)

include h


theorem conclusion (t : ∀ i, (u i).TopAnswer)
    (ht : Word Γ (fun i => Jobs.response (u i).readout (t i)))
    (v : ∀ i, (u i).ChartCoset)
    (hv : ∀ i, (u i).allowed (w i) (t i) = some (v i))
    (b : ∀ i, (u i).Probe)
    (hb : Word Γ (fun i => Jobs.response (u i).overKernel (b i)))
    (c : ∀ i, (u i).ChartAnswer)
    (hc : Word Γ (fun i => Jobs.response (u i).Cover.subtype (c i))) :
    Word Γ (fun i => Jobs.vectorReply (u i).N
      ((u i).conclusion (b i) (v i) (c i))) :=
  h.fields.shorten _ (h.finalReply t ht v hv b hb c hc)

end Cells

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
