module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Limits

@[expose] public section

/-!
# Local space for the batch scheduler

Only the current frame and the pending slots of one stage are
counted here. The generic stack implementation accounts separately
for nesting. The frame bounds hold on the entire actual trace.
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

open GI.RAM.First.Labels (pair_length)

namespace Round

variable {z : Ground} {N : ℕ} (u : Round z)
    (h : Limits z N) (hn : u.p.n + 1 ≤ N) (fit : Fits z N u.B u.path)

include h hn

theorem slots_bound : u.x.slots.length ≤ N*N*N := by
  rw [Stage.slots,Abelian.Triples.length]
  have hm := (Nat.le_succ _).trans (u.parents hn)
  have hq := (Nat.le_succ _).trans (u.reps h)
  exact Nat.mul_le_mul (Nat.mul_le_mul hm hm) hq

theorem jobs_bound : (tickets u.x.m u.x.L.reps.length).length ≤ N*N*N*(2*(N+N+N)+1) := by
  have hm : u.x.m ≤ N := (Nat.le_succ _).trans (u.parents hn)
  have hq : u.x.L.reps.length ≤ N := (Nat.le_succ _).trans (u.reps h)
  exact (tickets_size _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm hm) hq)
    (by omega))

theorem replies_bound (D : z.At u.U) (hs : z.Short (B := u.U) D) :
    (u.x.replies D).length ≤ N*N*N*(2*N^7+1) := by
  have hw := frames_bound (u.x.reply D) u.x.slots (N^7)
    (fun j _ => h.reply (u.x.raw D j) (u.x.short D hs j))
  exact hw.trans (Nat.mul_le_mul_right _ (u.slots_bound h hn))

include fit

theorem packet_bound : u.packet.length ≤ 2*N+N^14+1 := by
  have hp := h.packet u.p hn
  change u.head.length ≤ N at fit
  rw [packet,pair_length]
  omega

theorem slot_bound (j : u.x.Slot) : (start (u.slotHeader ++ ticket j)).length ≤ space N := by
  have hp := u.packet_bound h hn fit
  rw [packet,pair_length] at hp
  have hm := u.parents hn
  have hq := u.reps h
  have ht := ticket_size j
  rw [slot_eq]
  unfold space
  simp only [First.Quartic.LabelStack.start,List.length_cons,pair_length]
  omega

theorem batch_bound (D : z.At u.U) (hs : z.Short (B := u.U) D) :
    footprint u.packet u.slotHeader [] (tickets u.x.m u.x.L.reps.length) (u.x.replies D) ≤
      space N := by
  have hp := u.packet_bound h hn fit
  rw [packet,pair_length] at hp
  have hj := u.jobs_bound h hn
  have hr := u.replies_bound h hn D hs
  unfold footprint space slotHeader
  simp only [pair_length,List.length_cons,List.length_nil]
  omega

end Round

end GI.Quartic.TableRAM.Lifted.Cover.Traversal


