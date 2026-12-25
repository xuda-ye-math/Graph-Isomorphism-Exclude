module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Ordered.Installed
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Result
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Packet

@[expose] public section

/-!
# Installed vector scripts from a single walk on ordered packets

The packet invariant holds for the actual query and every other query
displayed by the same word. Thus, after branching, the same uniform
program may be read at the split or terminal presentation. The split
branch uses the complete verified transcript, including the probe.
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

namespace Ordered

variable {T : Endgame.Schedule}

private theorem presentations {s : Layers.Source} (h : Used T s) :
    ∃ q : Jobs.Transport.Query, s.d = q.d ∧ s.v = q.word ∧ ¬q.trivial ∧
      (Core.Divides q → ∃ x : Split.Scene, s = x.sample) ∧
      (¬Core.Divides q → ∃ x : Endgame.Scene T, s = x.sample) := by
  rcases h.1 with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact ⟨x.parent,rfl,rfl,Visible.recursive_live x.y,fun b => (x.stops b).elim,
      fun _ => ⟨x,rfl⟩⟩
  · have hd : Core.Divides x.parent := ⟨x.r,x.selected⟩
    exact ⟨x.parent,rfl,rfl,Visible.recursive_live x.c.job,fun _ => ⟨x,rfl⟩,
      fun b => (b hd).elim⟩

private theorem ready {α : Type} {Γ : Context α}
    {s : α → Layers.Source} (hs : ∀ i, Used T (s i))
    (dd : Num Γ (fun i => (s i).d)) (scale : Num Γ (fun i => GI.Quartic.OrdinaryRAM.Timing.work (s i).d))
    (word : Word Γ (fun i => (s i).v)) (q : α → Jobs.Transport.Query)
    (hd : ∀ i, (s i).d = (q i).d) (hv : ∀ i, (s i).v = (q i).word)
    (hl : ∀ i, ¬(q i).trivial) : Core.Ready Γ q := by
  refine ⟨⟨fun i => hd i ▸ (s i).hd,hl,dd.congr hd,
    scale.congr (fun i => congrArg GI.Quartic.OrdinaryRAM.Timing.work (hd i)),
    Jobs.Transport.Data.of_word (word.congr hv)⟩,?_⟩
  intro i
  apply Packet.nodup (q := q i)
  rw [← hv i]
  exact (hs i).2

theorem program (walk : Core.Program) (stop : Endgame.Indexed T) :
    Visible.Plays (Used T) := by
  intro α Γ s hs dd scale word
  choose q hd hv hl split single using fun i => presentations (hs i)
  have h := ready hs dd scale word q hd hv hl
  let P := fun i => Core.Divides (q i)
  refine Layers.Plays.cases (P := P) (walk.which h) ?_ ?_
  · let f := @Subtype.val α P
    choose x eq using fun i : Subtype P => split i.val i.property
    have g := ready (fun i => hs (f i)) (dd.reindex f) (scale.reindex f) (word.reindex f)
      (fun i => (x i).parent) (fun i => congrArg Layers.Source.d (eq i))
      (fun i => congrArg Layers.Source.v (eq i)) (fun i => Visible.recursive_live (x i).c.job)
    have cuts := walk.cuts g (fun i => (x i).r) (fun i => (x i).selected)
    exact (Split.division x ⟨g.data,cuts⟩).congr (fun i => congrArg Layers.Source.log (eq i).symm)
      (fun i => congrArg Layers.Source.answer (eq i).symm)
  · let f := @Subtype.val α (fun i => ¬P i)
    choose x eq using fun i : {i // ¬P i} => single i.val i.property
    have g := ready (fun i => hs (f i)) (dd.reindex f) (scale.reindex f) (word.reindex f)
      (fun i => (x i).parent) (fun i => congrArg Layers.Source.d (eq i))
      (fun i => congrArg Layers.Source.v (eq i)) (fun i => Visible.recursive_live (x i).y)
    have lift := walk.lifts g (fun i => (x i).s) (fun i => (x i).selected)
    exact (stop x ⟨g.toInput,lift⟩ g.ordered).congr (fun i => congrArg Layers.Source.log (eq i).symm)
      (fun i => congrArg Layers.Source.answer (eq i).symm)

end Ordered

end GI.Quartic.Large.Linear.Jobs.VectorRAM

