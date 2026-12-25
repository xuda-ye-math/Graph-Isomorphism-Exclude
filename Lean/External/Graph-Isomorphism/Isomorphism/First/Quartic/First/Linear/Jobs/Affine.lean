module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Vector
public import Isomorphism.First.Quartic.Ordinary.Regular.Format
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Rows
public import GIReduce.Bound.Layers.Encoding

@[expose] public section

/-!
# The regular caller's two affine branches

The top branch sends the descended affine equation. The active
branch also retains the ambient slices, the original pair and the
image of each generator in the ambient and top actions. A linear
origin or two chief section lists identify its continuation.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

open GI.RAM GI.Quartic.OrdinaryRAM GI.Faithful.Ordinary.Elementary
open GI.Faithful.Layer
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [B.VectorLayer U] {F : Frame j}

section Shape

variable {p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {x : GI.Vector.Affine.Job N}

def shapeWord : x.Shape → Bits
  | .linear v _ => false :: First.Quartic.Inflation.Affine.row N.coords v
  | .perfect w _ =>
    let c := Codec.permutation (Fintype.card P)
    true :: (c.list.put (w.lower.gens.map (cover N)) ++
      c.list.put (w.upper.gens.map (cover N)) ++ c.put (cover N w.seed))

end Shape

variable (measure : ℕ) (q : Task B U k)

def affineData (F : Frame j) : Bits :=
  let N := q.leaf.frame
  let M := q.entry.frame
  let ambient := (Codec.permutation _).list.put (N.gens.map ((cover M).comp q.leaf.source.embed))
  let top := (Codec.permutation _).list.put (N.gens.map (q.top F))
  Driver.frame (packet F) ++ Driver.frame B.generatorBits ++ Driver.frame U.generatorBits ++
    Driver.frame ((j.single hd).pairBits q.entry.pair) ++
    Driver.frame (First.Quartic.Inflation.Affine.packet (cover M) q.entry.job) ++
    Driver.frame (First.Quartic.Inflation.Affine.packet (cover N) q.leaf.job) ++
    Driver.frame ambient ++ Driver.frame top

def affineBranch (F : Frame j) : ∀ b : Elementary.Branch q F, Regular.Payload b.Reply
  | .top a =>
    let ρ := (q.top F).range.subtype
    ⟨false :: (Codec.nat.put measure ++
      First.Quartic.Inflation.Affine.packet ρ a.job),response ρ⟩
  | .active s _ =>
    ⟨true :: (shapeWord s ++ Codec.nat.put measure ++ affineData q F),vectorReply q.leaf.frame⟩

def affinePacket (input : Elementary.Call F hd k) : Regular.Payload input.Reply :=
  affineBranch measure input.request.task F input.request.branch

theorem affinePacket_injective (input : Elementary.Call F hd k) :
    Function.Injective (affinePacket measure input).reply := by
  obtain ⟨B,U,_,q,_,b⟩ := input
  cases b with
  | top => exact response_injective _ (q.top F).range.subtype_injective
  | active => exact vectorReply_injective _

end GI.Quartic.Large.Linear.Jobs
