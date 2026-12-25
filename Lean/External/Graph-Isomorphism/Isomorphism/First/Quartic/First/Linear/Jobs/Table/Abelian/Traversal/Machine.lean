module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Traversal.Dispatch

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

namespace GI.Quartic.TableRAM.Primitive.Abelian.Traversal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LabelStack
open GI.RAM.First.Labels (pair readPair writePair)
open Labelled

variable {r : Rates} {a : ℕ}

structure Final (z : Ground r a) where
  p : RowPacket z
  hb : z.kernel ≤ p.τ.toPerm.ker

structure Trial (z : Ground r a) where
  u : Round z
  s : u.x.Slot

structure Return (z : Ground r a) where
  u : Round z
  D : z.At u.U

namespace Trial

variable {z : Ground r a} (t : Trial z)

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

def log : List z.wide.x.Request :=
  match t.search with
  | none => []
  | some c => z.wide.log (t.impose c.rep)

end Trial

def high : Machine r a :=
  rule (I := Final) (fun _ v => v.p.packet)
    (fun z v => .done (z.wide.out (v.p.board.upper v.hb)))
    (fun z v => z.wide.log (v.p.board.upper v.hb))

def low : Machine r a :=
  rule (I := Round) (fun _ u => u.packet) (fun _ u => .tail u.waiting) (fun _ _ => [])

def trial : Machine r a :=
  rule (I := Trial) (fun _ t => pair t.u.packet (ticket t.s))
    (fun _ t => t.move) (fun _ t => t.log)

def complete : Machine r a :=
  rule (I := Return) (fun _ t => pair t.u.packet (t.u.x.replies t.D))
    (fun _ t => .tail ((t.u.parent t.D).entry t.u.U t.u.xs)) (fun _ _ => [])

def entry : Machine r a := fun z => branch (trial z) (branch (low z) (high z))
def machine : Machine r a := fun z => scanner (entry z) (complete z)

theorem run_high (aut : Family a) : Runs (r := r) high (a := a) := by
  apply run_rule
  intro α Γ z k v t port hp ht
  have h := Seen.ofPacket (b := fun i => (v i).p.board) k hp
  exact Stack.returned (h.upper aut (fun i => (v i).hb) port) ht

theorem run_low : Runs (r := r) (a := a) low := by
  apply run_rule
  intro α Γ z k u t _ hp ht
  exact Plays.done (Stack.begin_word (begin_queue (u := u) k hp) ht)

theorem run_complete : Runs (r := r) (a := a) complete := by
  apply run_rule
  intro α Γ z k v t _ hw ht
  obtain ⟨hp,hy⟩ := readPair hw
  have h := parse (u := fun i => (v i).u) k hp
  have next := h.visible.parent (fun i => (v i).D) hy
  exact Plays.done (Stack.begin_word
    (h.next (p := fun i => (v i).u.parent (v i).D) next) ht)


end GI.Quartic.TableRAM.Primitive.Abelian.Traversal

