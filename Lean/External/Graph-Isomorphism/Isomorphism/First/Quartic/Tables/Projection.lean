module

public import Isomorphism.First.Quartic.Tables.Rebase
public import GIMachine.First.Affine.Upper.Loop

@[expose] public section

/-!
# Contents of the intersection stack

The ambient wire of a sent operand is the original subgroup wire.
After the conjunction, the full subgroup operand ensures that even
the generators of the result can be read back without changing that
wire or the order of its entries.
-/

namespace GI.Quartic.Table.Intersections

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.Graph.FirstPlans.Frame.Layers.Primitive.Affine
open GI.RAM GI.RAM.First.Affine.Upper GI.Tables

variable {d : ℕ} {r : Rates} {w : Graph.Payload} {h : GammaHat d w.baseGroup}
    {hf : w.FaithfulFirst} {H : Type} [Group H]
    (S : Fixed.Scope (base w h hf) H) (l : List (Answer H))

theorem wire_send (z : Answer H) :
    First.Listed.wire (w.firstBase h hf) (S.send z) = First.Listed.wire S.base z := by
  exact congrArg (Faithful.Payload.cosetCodec w.p).option.put (S.send_project z)

theorem bundle :
    First.Listed.bundle (w.firstBase h hf) (S.operands l) =
      frames (First.Listed.wire S.base) l.reverse ++
        Driver.frame (First.Listed.wire S.base (Orbit.start S.base)) := by
  rw [Fixed.Scope.operands,List.map_cons,First.Listed.bundle_cons,wire_send,First.Listed.bundle,
    ← List.map_reverse,List.flatMap_map]
  simp only [frames,wire_send]

variable (g : Replies w h hf r) (hd : 5 ≤ d)
    (hg : ∀ q : r.Request (base w h hf) (w.firstTable h hf), q.val.Good w.p (g q))

include hg in
theorem projection :
    let A := Listed.conjunction (w.firstBase h hf) r (w.firstTable h hf)
      ((by decide : 1 ≤ 5).trans hd) (S.operands l)
    let B := S.impose r (w.firstTable h hf) ((by decide : 1 ≤ 5).trans hd) l
    Orbits.wire w h hf (A.run (replies g)) = First.Listed.wire S.base (B.run g) ∧
      (A.requests (replies g)).map includeTask = B.requests g := by
  let u := Listed.conjunction (base w h hf) r (w.firstTable h hf)
    ((by decide : 1 ≤ 5).trans hd) (S.operands l)
  have hA := Listed.conjunction_exact (base w h hf) r (w.firstTable h hf)
    ((by decide : 1 ≤ 5).trans hd) g (S.operands l) (fun q _ => hg q)
  rw [S.operands_exact] at hA
  have hi : (GeneratorCoset.interpret (u.run g)).solutions ⊆ Set.range S.embed :=
    hA.le.trans (Set.image_subset_range _ _)
  obtain ⟨answer,log⟩ := conjunction g hd hg (S.operands l)
  dsimp only [Fixed.Scope.impose,Query.run,Query.requests]
  rw [Query.run_bind,Query.run,Query.requests_bind,Query.requests,List.append_nil,answer]
  refine ⟨?_,log⟩
  unfold Orbits.wire First.Listed.wire
  rw [S.read_project hi]
  rfl

end GI.Quartic.Table.Intersections
