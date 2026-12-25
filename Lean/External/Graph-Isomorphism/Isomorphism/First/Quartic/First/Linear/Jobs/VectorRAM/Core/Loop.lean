module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.State

@[expose] public section

/-!
# Replaying the bounded homogeneous core loop

Only the two permutation lists are loop variables. Once a terminal
state is reached the transition preserves its packet. After the last
iteration the output calculation reads the resulting state once.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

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

namespace Core

open GI.RAM.First GI.RAM.First.Image
open GI.Vector.Homogeneous

variable {α β : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}

open GI.Vector.Homogeneous.Relative
open GI.Quartic.Large.Linear.Jobs.Transport (Query)

structure Ready (Γ : Context α) (x : α → Jobs.Transport.Query) : Prop extends Input Γ x where
  ordered : ∀ i, (x i).N.points.Nodup

namespace Ready

variable (h : Ready Γ x)

include h

theorem pull {Δ : Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (r j) i = Γ.val j (e i)) : Ready Δ (fun i => x (e i)) :=
  ⟨⟨fun i => h.five (e i),fun i => h.live (e i),h.degree.pull e r he,h.scale.pull e r he,
    Jobs.Transport.Data.of_word (h.data.word.pull e r he)⟩,fun i => h.ordered (e i)⟩

theorem reindex (f : β → α) : Ready (Γ.reindex f) (fun i => x (f i)) :=
  h.pull f id (fun _ _ => rfl)

theorem liftFin (n : α → ℕ) : Ready (Γ.bindFin n) (fun z => x z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

end Ready

structure Recorded (Γ : Context α) (x : α → Jobs.Transport.Query)
    (s : ∀ i, State (x i)) : Prop where
  rows : Word Γ (fun i => listWord (x i) (s i).rows.gens)
  base : Word Γ (fun i => listWord (x i) (s i).base.gens)

namespace Recorded

variable {s : ∀ i, State (x i)}

theorem write (r : Recorded Γ x s) : Word Γ (fun i => packet (x i) (s i)) :=
  r.rows.append r.base

theorem read (h : Word Γ (fun i => packet (x i) (s i))) : Recorded Γ x s := by
  have ht := Jobs.Transport.Cursor.cut
    (x := fun i => (s i).rows.gens.map (cover (x i).N))
    (tail := fun i => listWord (x i) (s i).base.gens)
    (fun i => (Jobs.Transport.Cursor.perm (x i).n).list) h
  exact ⟨ht.1,ht.2⟩

theorem pull (r : Recorded Γ x s) {Δ : Context β} (e : β → α) (f : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (f j) i = Γ.val j (e i)) :
    Recorded Δ (fun i => x (e i)) (fun i => s (e i)) :=
  ⟨r.rows.pull e f he,r.base.pull e f he⟩

theorem reindex (r : Recorded Γ x s) (e : β → α) :
    Recorded (Γ.reindex e) (fun i => x (e i)) (fun i => s (e i)) :=
  r.pull e id (fun _ _ => rfl)

end Recorded

def Initializes : Prop :=
  ∀ {α : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}, Ready Γ x →
    Recorded Γ x (fun i => start (x i))

def Round : Prop :=
  ∀ {α : Type} {Γ : Context α} {x : α → Jobs.Transport.Query},
    Ready Γ x → ∀ s : ∀ i, State (x i), Recorded Γ x s →
    Word Γ (fun i => packet (x i) (step (x i) (s i))) ∧
    Word Γ (fun i => emit (x i) (s i))

def Program : Prop :=
  ∀ {α : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}, Ready Γ x →
    Word Γ (fun i => code (x i) (x i).A.findCore)

theorem replay (first : Initializes) (advance : Round) : Program := by
  intro α Γ x h
  let s := fun i j => (step (x i))^[j] (start (x i))
  let w := fun i j => packet (x i) (s i j)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have seed := (first h).write
  have input : Ready Δ (fun z => x z.1) := h.pull Prod.fst some (fun _ _ => rfl)
  have old : Recorded Δ (fun z => x z.1) (fun z => s z.1 z.2) :=
    Recorded.read (Word.input Δ none)
  have next : Word Δ (fun z => w z.1 (z.2+1)) := by
    apply (advance input _ old).1.congr
    intro z
    simp only [s,w,Function.iterate_succ_apply']
  have hn := h.data.degree
  have sq := (hn.mul hn).congr fun i => (pow_two (x i).n).symm
  have count := sq.add (Num.const Γ 1)
  have space := Atom.Probe.space_num hn sq
  have done : Recorded Γ x (fun i => s i (stages (x i))) :=
    Recorded.read (Word.iterate (v := w) seed count next (space.add space)
      (fun i j _ => short (x i) (s i j)))
  exact (advance h _ done).2.congr fun i => final_eq (x i)

end Core

end GI.Quartic.Large.Linear.Jobs.VectorRAM

