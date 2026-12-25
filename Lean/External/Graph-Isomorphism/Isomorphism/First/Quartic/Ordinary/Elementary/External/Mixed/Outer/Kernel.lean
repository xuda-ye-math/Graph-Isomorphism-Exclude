module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Replay
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Loop
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Targets
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Process.Return
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Calls

@[expose] public section

/-!
# The full table on the actual group of a mixed node
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset

open Formula Image Mixed.Cover
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay (receipts wrap)
open GI.RAM.ShortRead GI.Position.Batches
open Mixed.Local (Task)

abbrev Matrix (a : Task) := Cells a.N.L (Axis (board a))
abbrev Cell (a : Task) := Result a.N.L
abbrev ρ (a : Task) := RightAction.ofPerm (positionImage a.N.A.action a.N.η)

def fields (a : Task) (c : Matrix a) : Data (board a) :=
  fun I J => Pullback.reply a.act (c I J)

def initial (a : Task) : Matrix a :=
  pad a.N.R.actual (· ∈ a.C.p.points)
    (fun i j => a.cells (GI.Tables.Subset.locate a.C.p i) (GI.Tables.Subset.locate a.C.p j))

abbrev pulse (a : Task) := pass (ρ a) (board a).d a.N.R.actual a.N.intersection
abbrev rounds (a : Task) := 2 ^ Nat.clog 2 (board a).d.points.length

theorem precise (a : Task) :
    ((a.subset.run a.cells).run a.N.intersection) =
      ((pulse a)^[rounds a] (initial a)) ∅ ∅ :=
  replay (ρ a) (board a).d a.N.R.actual a.N.intersection _ (initial a)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

structure Input (Γ : Context α) (a : α → Task) : Prop where
  masks : Mixed.Cover.Input Γ a
  groups : EqualizerRAM.Exposed Γ (fun i => (a i).N.R) (fun i => (a i).S.v)

abbrev Available (Γ : Context α) (a : α → Task) (c : ∀ i, Matrix (a i)) :=
  Read Γ (board ∘ a) (fun i => fields (a i) (c i))

abbrev Returned (Γ : Context α) (a : α → Task) (r : ∀ i, Cell (a i)) :=
  Word Γ (fun i => Pullback.reply (a i).act (r i))

namespace Input

variable (h : Input Γ a)

include h

theorem pull (e : β → α) (r : Γ.Key → Δ.Key) (he : ∀ j i, Δ.val (r j) i = Γ.val j (e i)) :
    Input Δ (a ∘ e) := ⟨h.masks.pull e r he,h.groups.pull e r he⟩

theorem reindex (e : β → α) : Input (Γ.reindex e) (a ∘ e) :=
  h.pull e id (fun _ _ => rfl)

theorem full : Full Γ (board ∘ a) :=
  ⟨Mixed.Cover.enumerate (A := board ∘ a) h.masks.count h.masks.power⟩

theorem roots : Returned Γ a (fun i => whole (a i).N.R.actual) := by
  apply ((Word.bit Γ true).append (Word.append h.masks.actual
    (Scan.Table.identity h.masks.width))).congr
  intro i
  simp only [whole,Pullback.reply,Option.map_some,Codec.option,GI.Faithful.Payload.cosetCodec,
    Codec.pair,Codec.via,GeneratorCoset.project,map_one,List.cons_append,List.nil_append]

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer
