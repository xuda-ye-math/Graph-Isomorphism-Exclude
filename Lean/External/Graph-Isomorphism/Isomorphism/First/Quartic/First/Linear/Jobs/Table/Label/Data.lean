module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Problem
public import GIMachine.First.Quartic.Radical.Parents

@[expose] public section

/-!
# Shared tapes for restriction recursion

The visible generators carry the point action. The parent action
follows by looking up a child in each fibre, acting on that child
and looking up its new parent.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

variable {α β : Type} {Γ : Context α} {p : α → Problem}
    (h : Known Γ p)

include h

theorem Known.weaken {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Known Δ (fun j => p (e j)) where
  degree := h.degree.pull e inc.port inc.value
  size := h.size.pull e inc.port inc.value
  n := h.n.pull e inc.port inc.value
  m := h.m.pull e inc.port inc.value
  k := h.k.pull e inc.port inc.value
  start := h.start.pull e inc.port inc.value
  mode := h.mode.pull e inc.port inc.value
  width := h.width.pull e inc.port inc.value
  cap := h.cap.pull e inc.port inc.value
  parent := h.parent.pull e inc.port inc.value
  mask := h.mask.pull e inc.port inc.value
  points := h.points.weaken inc
  motion := h.motion.weaken inc
  cell f j := h.cell (fun i => e (f i)) ⟨j.port ∘ inc.port,
    fun k i => (j.value (inc.port k) i).trans (inc.value k (f i))⟩

theorem Known.gens : PermList Γ (fun i => (p i).base.gens.map (p i).base.action) := by
  apply Word.congr (First.Direct.Extension.left h.size h.n h.points)
  intro i
  dsimp only
  rw [List.map_map]
  rfl

theorem Known.parentColumns :
    Scan.Batch Γ (fun i => (p i).base.gens.map ((p i).base.action.prod (p i).σ.toPerm)) :=
  First.Quartic.Transitive.parent_batch (fun i => (p i).P) h.n h.m h.parent
    (fun i => (p i).base) h.size h.points

theorem Known.shared : Word Γ (fun i => First.Quartic.Restriction.shared (p i).base (p i).P) :=
  h.size.put.append (h.n.put.append (h.m.put.append
    (First.Labels.writePair h.parent (First.Labels.writePair h.points h.parentColumns))))

end GI.Quartic.TableRAM.Primitive.Labelled

