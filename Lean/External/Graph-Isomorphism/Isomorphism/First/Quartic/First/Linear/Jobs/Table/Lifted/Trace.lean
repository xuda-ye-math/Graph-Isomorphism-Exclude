module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Traversal.Clock
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Space

@[expose] public section

/-!
# Correct traces of the terminal call and one suspended trial

The trace certifies the exact order of port requests. On a missing
alignment it consists of a single empty return. On a hit it first
executes the matrix preparation and then follows the induction
hypothesis for the remaining series on the conjugation rows.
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
open Abelian.Traversal (steps steps_pos steps_mono trial_steps pay bill)
open Abelian.Traversal (ticket tickets counters tickets_word ticket_size tickets_size)

def Route (z : Ground) (N : ℕ) (B : Node z.y.x) (xs : Path z)
    (D : z.At B) (t : ℕ) : Prop :=
  ∀ (p : RowPacket z) (hb : B.group.comap z.D.project ≤ p.τ.toPerm.ker), p.n+1 ≤ N →
    Trace (machine z) (space N) (p.entry B xs) (z.place.out (D p.τ hb p.c))
      (z.place.log (D p.τ hb p.c)) (steps p.n t)

variable {z : Ground} {N t : ℕ}

theorem upper_route (h : Limits z N) (fit : Fits z N z.y.z.base []) :
    Route z N z.y.z.base [] z.upper 1 := by
  intro p hb hn
  apply Trace.raise _ (steps_pos p.n (le_refl 1))
  apply Trace.done (h.entry p hn _ [] fit)
  rw [RowPacket.entry,input,ite_eq_left rfl]
  exact initial (entry z) (complete z) (show high z p.packet
    (.done (z.place.out (z.upper p.τ hb p.c))) (z.place.log (z.upper p.τ hb p.c)) from
      ⟨⟨p,hb⟩,rfl,rfl,rfl⟩)

namespace Round

variable (u : Round z) (j : u.x.Slot)

theorem send : machine z (start (u.slotHeader ++ ticket j))
    (Trial.move (z := z) ⟨u,j⟩) (Trial.log (z := z) ⟨u,j⟩) := by
  rw [u.slot_eq]
  exact initial (entry z) (complete z)
    (show trial z (pair u.packet (ticket j)) (Trial.move (z := z) ⟨u,j⟩)
      (Trial.log (z := z) ⟨u,j⟩) from ⟨⟨u,j⟩,rfl,rfl,rfl⟩)

theorem miss (D : z.At u.U) (e : u.x.align j.1.1 j.1.2 = none) :
    machine z (start (u.slotHeader ++ ticket j)) (.done (u.x.reply D j)) (u.x.log D j) := by
  have q := u.send j
  unfold Trial.move Trial.log Trial.search Trial.b Trial.e at q
  unfold Stage.reply Stage.raw Stage.log
  dsimp only at q
  rw [e] at q ⊢
  exact q

theorem hit (v : GeneratorCoset z.H) (e : u.x.align j.1.1 j.1.2 = some v) :
    machine z (start (u.slotHeader ++ ticket j))
      (.tail ((u.child j.1.1 v.rep j.2).entry u.U u.xs))
      (z.place.log (u.x.impose j.1.1 v.rep j.2)) := by
  have q := u.send j
  unfold Trial.move Trial.log Trial.search Trial.b Trial.e at q
  dsimp only at q
  rw [e] at q
  exact q

variable (D : z.At u.U) (h : Limits z N) (hn : u.p.n+1 ≤ N)
    (fit : Fits z N u.B u.path) (recurs : Route z N u.U u.xs D t)

include h hn fit recurs

theorem trial_trace :
    Trace (machine z) (space N) (start (u.slotHeader ++ ticket j))
      (u.x.reply D j) (u.x.log D j) (1 + steps u.x.L.reps.length t) := by
  have size := u.slot_bound h hn fit j
  cases e : u.x.align j.1.1 j.1.2 with
  | none => exact (Trace.done size (u.miss j D e)).raise (Nat.le_add_right _ _)
  | some v =>
    have child := recurs (u.child j.1.1 v.rep j.2) u.x.conj_ker (u.reps h)
    have run := Trace.tail size (u.hit j v e) child
    unfold Stage.reply Stage.log Stage.raw
    rw [e]
    dsimp only
    rw [u.x.trial_log]
    exact run

end Round

end GI.Quartic.TableRAM.Lifted.Cover.Traversal


