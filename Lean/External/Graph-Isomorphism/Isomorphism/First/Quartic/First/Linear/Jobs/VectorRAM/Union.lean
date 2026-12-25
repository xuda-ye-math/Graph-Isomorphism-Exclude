module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Terminal.Scene
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Source
public import Isomorphism.First.Quartic.Ordinary.Layers.Compose

@[expose] public section

/-!
# A common physical decision for the two kinds of vector dialogues

The core search decides which program to run. The choice of a witness
for the semantic source below never supplies a branch bit to the RAM.
The decision is computed from the visible packet, even when the same
packet has several semantic descriptions.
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

def Division : Prop :=
  ∀ {α : Type} {Γ : Context α} (x : α → Split.Scene), Split.Input Γ x →
    Layers.Plays Γ (fun i => (x i).sample.log) (fun i => (x i).sample.answer)

def Allowed (T : Endgame.Schedule) (s : Layers.Source) : Prop :=
  Endgame.Supports T s ∨ Split.Supports s

private theorem classify {s : Layers.Source} (h : Allowed T s) :
    ∃ q : Jobs.Transport.Query, s.d = q.d ∧ s.v = q.word ∧ ¬q.trivial ∧
      (Core.Divides q → Split.Supports s) ∧ (¬Core.Divides q → Endgame.Supports T s) := by
  rcases h with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact ⟨x.parent,rfl,rfl,Visible.recursive_live x.y,fun b => (x.stops b).elim,
      fun _ => ⟨x,rfl⟩⟩
  · have hd : Core.Divides x.parent := ⟨x.r,x.selected⟩
    exact ⟨x.parent,rfl,rfl,Visible.recursive_live x.c.job,fun _ => ⟨x,rfl⟩,
      fun b => (b hd).elim⟩

theorem terminal_play (walk : Core.Computes) (stop : Endgame.Plays T) :
    Visible.Plays (Endgame.Supports T) := by
  intro α Γ s hs dd scale word
  choose x eq using hs
  have h : Core.Input Γ (fun i => (x i).parent) :=
    ⟨fun i => (x i).hd,fun i => Visible.recursive_live (x i).y,
      dd.congr (fun i => congrArg Layers.Source.d (eq i)),
      scale.congr (fun i => congrArg (fun z : Layers.Source => GI.Quartic.OrdinaryRAM.Timing.work z.d) (eq i)),
      Jobs.Transport.Data.of_word (word.congr (fun i => congrArg Layers.Source.v (eq i)))⟩
  have lift := walk.lifts h (fun i => (x i).s) (fun i => (x i).selected)
  exact (stop x ⟨h,lift⟩).congr (fun i => congrArg Layers.Source.log (eq i).symm)
    (fun i => congrArg Layers.Source.answer (eq i).symm)

theorem split_play (walk : Core.Computes) (divide : Division) :
    Visible.Plays Split.Supports := by
  intro α Γ s hs dd scale word
  choose x eq using hs
  have h : Core.Input Γ (fun i => (x i).parent) :=
    ⟨fun i => (x i).hd,fun i => Visible.recursive_live (x i).c.job,
      dd.congr (fun i => congrArg Layers.Source.d (eq i)),
      scale.congr (fun i => congrArg (fun z : Layers.Source => GI.Quartic.OrdinaryRAM.Timing.work z.d) (eq i)),
      Jobs.Transport.Data.of_word (word.congr (fun i => congrArg Layers.Source.v (eq i)))⟩
  have cuts := walk.cuts h (fun i => (x i).r) (fun i => (x i).selected)
  exact (divide x ⟨h.data,cuts⟩).congr (fun i => congrArg Layers.Source.log (eq i).symm)
    (fun i => congrArg Layers.Source.answer (eq i).symm)

theorem union_play (walk : Core.Computes) (stop : Endgame.Plays T) (divide : Division) :
    Visible.Plays (Allowed T) := by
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
    exact terminal_play walk stop (Γ := Γ.reindex f) (fun i => s (f i))
      (fun i => single (f i) i.property) (dd.reindex f) (scale.reindex f) (word.reindex f)

end GI.Quartic.Large.Linear.Jobs.VectorRAM
