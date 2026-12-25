module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Select

@[expose] public section

/-!
# Four rules for the lower controller

The entry rule starts the slot queue or runs the upper solver.
A slot either returns the empty answer immediately or prepares
a trial grid and transfers control to the next endpoint. Once
the replies are in the queue, the last rule builds the parent
matrix and transfers control to the next endpoint.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover.Traversal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open GI.Quartic.TableRAM.Primitive
open GI.Vector.Homogeneous.Terminal
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LabelStack
open GI.RAM.First.Labels (pair readPair writePair)
open Labelled
open Abelian.Traversal (ticket tickets counters tickets_word ticket_size tickets_size)

structure Final (z : Ground) where
  p : RowPacket z
  hb : z.kernel ≤ p.τ.toPerm.ker

structure Trial (z : Ground) where
  u : Round z
  s : u.x.Slot

structure Return (z : Ground) where
  u : Round z
  D : z.At u.U

namespace Trial

variable {z : Ground} (t : Trial z)

abbrev b := t.s.1.1
abbrev e := t.s.1.2
abbrev k := t.s.2
abbrev search := t.u.x.align t.b t.e
abbrev child (g : z.H) := (t.u.child t.b g t.k).entry t.u.U t.u.xs
abbrev impose (g : z.H) := t.u.x.impose t.b g t.k

def move : Jump :=
  match t.search with
  | none => .done [false]
  | some c => .tail (t.child c.rep)

def log : List z.place.x.Request :=
  match t.search with
  | none => []
  | some c => z.place.log (t.impose c.rep)

end Trial

def high : Machine :=
  rule (I := Final) (fun _ v => v.p.packet)
    (fun z v => .done (z.place.out (z.upper v.p.τ v.hb v.p.c)))
    (fun z v => z.place.log (z.upper v.p.τ v.hb v.p.c))

def low : Machine :=
  rule (I := Round) (fun _ u => u.packet) (fun _ u => .tail u.waiting) (fun _ _ => [])

def trial : Machine :=
  rule (I := Trial) (fun _ t => pair t.u.packet (ticket t.s))
    (fun _ t => t.move) (fun _ t => t.log)

def complete : Machine :=
  rule (I := Return) (fun _ t => pair t.u.packet (t.u.x.replies t.D))
    (fun _ t => .tail ((t.u.parent t.D).entry t.u.U t.u.xs)) (fun _ _ => [])

def entry : Machine := fun z => branch (trial z) (branch (low z) (high z))
def machine : Machine := fun z => scanner (entry z) (complete z)

theorem run_high : Runs high := by
  apply run_rule
  intro α Γ z k v t port hp ht
  have h := Seen.ofPacket (b := fun i => (v i).p.board) k hp
  exact Stack.returned (h.upper (fun i => (v i).hb) port) ht

theorem run_low : Runs low := by
  apply run_rule
  intro α Γ z k u t _ hp ht
  exact Plays.done (Stack.begin_word (begin_queue (u := u) k hp) ht)

theorem run_complete : Runs complete := by
  apply run_rule
  intro α Γ z k v t _ hw ht
  obtain ⟨hp,hy⟩ := readPair hw
  have h := parse (u := fun i => (v i).u) k hp
  have next := h.visible.parent (fun i => (v i).D) hy
  exact Plays.done (Stack.begin_word
    (h.next (p := fun i => (v i).u.parent (v i).D) next) ht)

end GI.Quartic.TableRAM.Lifted.Cover.Traversal


