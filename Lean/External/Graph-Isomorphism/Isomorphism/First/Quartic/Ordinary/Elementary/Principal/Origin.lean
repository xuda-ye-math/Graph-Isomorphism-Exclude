module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Roster
public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Cursor
public import GIMachine.Quartic.Elimination.Project

@[expose] public section

/-!
# Recovering both comparison vectors

After removing the linear branch tag, the origin is a counted row and
the suffix contains the original target. Addition uses the prime read
from the leaf packet. Neither the origin nor the new target is guessed.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.Quartic

structure Origin extends Source where
  v : toSource.N.V
  fixed : toSource.task.leaf.job.origin = some v
  branch : toSource.q.request.branch = .active (.linear v fixed) toSource.active

namespace Origin

variable (z : Origin)

def input := activeWord z.a.j.measure z.q (.linear z.v z.fixed)

abbrev target := z.task.leaf.job.target + z.v

theorem layout :
    z.input = Codec.nat.list.put (Affine.values z.N.coords z.v) ++ z.body := by
  rw [input,linear_word,List.append_assoc]
  rfl

end Origin

variable {α : Type}

structure Seen (Γ : Formula.Context α) (u : α → Origin) : Prop where
  data : Fields Γ (fun i => (u i).toSource)
  origin : Word Γ (fun i => Elimination.row (u i).N.coords.tests (u i).v)

namespace Seen

variable {Γ : Formula.Context α} {u : α → Origin}

theorem read (h : Word Γ (fun i => (u i).input)) : Seen Γ u := by
  simp only [Origin.layout] at h
  obtain ⟨hv,hw⟩ := Jobs.Transport.Cursor.cut
    (x := fun i => Affine.values (u i).N.coords (u i).v)
    (fun _ => Jobs.Transport.Cursor.nat.list) h
  exact ⟨Fields.read hw,hv⟩

theorem target (h : Seen Γ u) :
    Word Γ (fun i => Elimination.row (u i).N.coords.tests (u i).target) := by
  have hz := Elimination.zero_row (fun i => (u i).N.coords.tests) h.data.leaf.width
  have hn := Elimination.sub_row h.data.leaf.prime hz h.origin
  apply (Elimination.sub_row h.data.leaf.prime h.data.leaf.target hn).congr
  intro i
  rw [zero_sub,sub_neg_eq_add]

theorem pull (h : Seen Γ u) {β : Type} {Δ : Formula.Context β} (e : β → α)
    (r : Γ.Key → Δ.Key) (he : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Seen Δ (fun z => u (e z)) :=
  ⟨h.data.pull e r he,h.origin.pull e r he⟩

end Seen

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
