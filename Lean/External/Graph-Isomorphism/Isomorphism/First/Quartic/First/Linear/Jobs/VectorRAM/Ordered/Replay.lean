module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Ordered.Packet
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.ByCases
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Terminal.Choose

@[expose] public section

/-!
# Restricting the physical replay to visited vector words

The order proof is needed only after the common search reaches a
terminal. The test separating the branches remains the bit computed
by that search, with no extra header field and no external promise.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

open GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image

variable {T : Endgame.Schedule}

namespace Ordered

def Used (T : Endgame.Schedule) (s : Layers.Source) : Prop := Allowed T s ∧ Packet s.v

private theorem classify {s : Layers.Source} (h : Used T s) :
    ∃ q : Jobs.Transport.Query, s.d = q.d ∧ s.v = q.word ∧ ¬q.trivial ∧
      (Core.Divides q → Split.Supports s) ∧
      (¬Core.Divides q → ∃ x : Endgame.Scene T, s = x.sample ∧ x.N.points.Nodup) := by
  obtain ⟨hs,packet⟩ := h
  rcases hs with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact ⟨x.parent,rfl,rfl,Visible.recursive_live x.y,fun b => (x.stops b).elim,
      fun _ => ⟨x,rfl,Packet.nodup (q := x.parent) packet⟩⟩
  · have hd : Core.Divides x.parent := ⟨x.r,x.selected⟩
    exact ⟨x.parent,rfl,rfl,Visible.recursive_live x.c.job,fun _ => ⟨x,rfl⟩,
      fun b => (b hd).elim⟩

theorem play (walk : Core.Computes) (stop : Endgame.Indexed T) (divide : Division) :
    Visible.Plays (Used T) := by
  intro α Γ s hs dd scale word
  choose q hd hv hl split single using fun i => classify (hs i)
  have h : Core.Input Γ q :=
    ⟨fun i => hd i ▸ (s i).hd,hl,dd.congr hd,
      scale.congr (fun i => congrArg GI.Quartic.OrdinaryRAM.Timing.work (hd i)),
      Jobs.Transport.Data.of_word (word.congr hv)⟩
  let P := fun i => Core.Divides (q i)
  refine Layers.Plays.cases (P := P) (walk.which h) ?_ ?_
  · let f := @Subtype.val α P
    exact split_play walk divide (Γ := Γ.reindex f) (fun i => s (f i))
      (fun i => split (f i) i.property) (dd.reindex f) (scale.reindex f) (word.reindex f)
  · let f := @Subtype.val α (fun i => ¬P i)
    choose x eq ordered using fun i : {i // ¬P i} => single i.val i.property
    have g : Core.Input (Γ.reindex f) (fun i => (x i).parent) :=
      ⟨fun i => (x i).hd,fun i => Visible.recursive_live (x i).y,
        (dd.reindex f).congr (fun i => congrArg Layers.Source.d (eq i)),
        (scale.reindex f).congr (fun i => congrArg (fun z : Layers.Source => GI.Quartic.OrdinaryRAM.Timing.work z.d) (eq i)),
        Jobs.Transport.Data.of_word
          ((word.reindex f).congr (fun i => congrArg Layers.Source.v (eq i)))⟩
    have lift := walk.lifts g (fun i => (x i).s) (fun i => (x i).selected)
    exact (stop x ⟨g,lift⟩ ordered).congr (fun i => congrArg Layers.Source.log (eq i).symm)
      (fun i => congrArg Layers.Source.answer (eq i).symm)

end Ordered

end GI.Quartic.Large.Linear.Jobs.VectorRAM

