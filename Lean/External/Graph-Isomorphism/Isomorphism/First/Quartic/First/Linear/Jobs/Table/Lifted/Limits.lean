module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Execute

@[expose] public section

/-!
# Common size bounds for all stages of the lower recursion

The faithful degree does not change. The next row action is either
a quotient of the present rows or the conjugation action of the
chief section. The size of the latter is bounded by the image
degree raised to the fourteenth power.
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

open GI.RAM.First.Labels (pair_length)

structure Limits (z : Ground) (N : ℕ) : Prop where
  large : 16 ≤ N
  degree : z.s + 1 ≤ N
  square : z.s^2 ≤ N
  width : z.y.x.b^14 + 1 ≤ N

def Fits (z : Ground) (N : ℕ) (B : Node z.y.x) (xs : Path z) :=
  (endpoints z B xs).length ≤ N

def reserve (z : Ground) (T : Prefix (Node.bot z.y.x) z.y.z.base) (n : ℕ) :=
  16 + (z.s + 1) + z.s^2 + (z.y.x.b^14 + 1) + (n + 1) + (Affine.series T).length

def space (N : ℕ) :=
  let w := 2*N + N^14 + 1
  let slots := N*N*N
  4*(w + (2*w+2) + 0 + slots*(2*(N+N+N)+1) + slots*(2*N^7+1)) + 10

theorem reserved (z : Ground) (T : Prefix (Node.bot z.y.x) z.y.z.base) (n : ℕ) :
    Limits z (reserve z T n) ∧ n + 1 ≤ reserve z T n ∧
      Fits z (reserve z T n) (Node.bot z.y.x) (Affine.chain T) := by
  unfold reserve
  refine ⟨⟨by omega,by omega,by omega,by omega⟩,by omega,?_⟩
  have e : Affine.node (Node.bot z.y.x) = Codec.nat.put 0 := rfl
  unfold Fits endpoints names First.Affine.series
  rw [e]
  simp only [Codec.list,List.length_append,Codec.nat_length]
  omega

variable {z : Ground} {N : ℕ}

namespace Limits

variable (h : Limits z N)
include h

theorem generators : z.base.gens.length ≤ N := by
  have t := z.D.degree
  rw [z.same] at t
  exact t.trans h.square

theorem reply (c : Answer z.H) (hc : Compact z.s c) :
    (z.place.wire c).length ≤ N^7 :=
  GI.Graph.FirstPlans.Frame.Layers.Primitive.display_length z.base c hc h.degree
    ((by decide : 2 ≤ 16).trans h.large)

theorem packet (p : RowPacket z) (hn : p.n + 1 ≤ N) : p.packet.length ≤ N^14 := by
  apply (Nat.le_add_left _ 16).trans
  apply Tables.Size.packet p.board.packet h.large h.degree hn
  · change (z.base.gens.map _).length ≤ N
    erw [List.length_map]
    exact h.generators
  intro i j c hc
  change ((p.c i j).map (GeneratorCoset.project z.base.action)) = some c at hc
  obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp hc
  change (w.generators.map z.base.action).length ≤ _
  rw [List.length_map]
  exact (p.small i j w hw).trans (h.square.trans (Nat.le_self_pow (by decide) _))

theorem entry (p : RowPacket z) (hn : p.n + 1 ≤ N) (B : Node z.y.x) (xs : Path z)
    (fit : Fits z N B xs) : (p.entry B xs).length ≤ space N := by
  have hp := h.packet p hn
  unfold Fits at fit
  unfold RowPacket.entry input space
  split <;> simp only [First.Quartic.LabelStack.start,List.length_cons,pair_length] <;> omega

end Limits

namespace Round

variable (u : Round z)

theorem tail (h : Fits z N u.B u.path) : Fits z N u.U u.xs := by
  change u.head.length ≤ N at h
  rw [u.split,List.length_append] at h
  exact (Nat.le_add_left _ _).trans h

theorem reps (h : Limits z N) : u.x.L.reps.length + 1 ≤ N :=
  (Nat.succ_le_succ (u.x.count.le.trans u.x.size)).trans h.width

theorem parents (hn : u.p.n + 1 ≤ N) : u.x.m + 1 ≤ N :=
  (Nat.succ_le_succ u.x.layer.count_le).trans hn

end Round

end GI.Quartic.TableRAM.Lifted.Cover.Traversal


