module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Join.Stabilizer
public import Isomorphism.First.Quartic.Projection.Cyclic.Pairs

@[expose] public section

/-!
# Computing a projected cell

An empty source cell stays empty. For a nonempty one, append the
Schreier generators for the kernel roots fixing the source block,
project the result into the joint action and compress there. This
uses the saved representative and precisely the prescribed order of
the two generator lists.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Join

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.ShortRead
open GI.Vector.Homogeneous.Relative

namespace Query

variable (q : Query) (i k : q.a.labels)

abbrev saved := (q.a.cells i k).data
abbrev entries := (q.saved i k).getD ⟨[],1⟩
abbrev rootsAt := q.child.problem.blockRows q.a.system i q.child.problem.roots
abbrev enlarged :=
  (q.child.problem.projectEnlarge q.a.system i (q.a.cells i k)).map
    (GeneratorCoset.project (q.child.problem.visibleTop q.a.system))
abbrev reduced := q.child.problem.projectCells q.a.system q.a.cells i k

theorem enlarged_word :
    (if (vectorReply q.child.frame (q.saved i k)).headD false then
      true :: ((Codec.permutation q.dimension).list.put
        (((q.entries i k).generators.map q.joint) ++ (q.rootsAt i).map q.joint) ++
        (Codec.permutation q.dimension).put (q.joint (q.entries i k).rep))
      else [false]) =
    Pullback.reply q.a.projectedTop.action (q.enlarged i k) := by
  unfold enlarged projectEnlarge entries saved
  cases (q.a.cells i k).data with
  | none => rfl
  | some c =>
    let v := q.child.problem.visibleTop q.a.system
    let u := q.a.projectedTop.action
    let code := Codec.permutation q.dimension
    change true :: (code.list.put (c.generators.map q.joint ++ (q.rootsAt i).map q.joint) ++
      code.put (q.joint c.rep)) =
      true :: (code.list.put (((c.generators ++ q.rootsAt i).map v).map u) ++ code.put (u (v c.rep)))
    rw [List.map_map,List.map_append]
    rfl

end Query

namespace Data

variable {α : Type} {Γ : Context α} {X : α → Query} (h : Data Γ X)
    (i k : ∀ a, (X a).a.labels)
    (hi : Num Γ (fun a => label (X a).a (i a)))
    (hk : Num Γ (fun a => label (X a).a (k a)))

include h hi hk

theorem enlarged :
    Word Γ (fun a => Pullback.reply (X a).a.projectedTop.action
      ((X a).enlarged (i a) (k a))) := by
  let z := fun a => (X a).saved (i a) (k a)
  let c := fun a => (X a).entries (i a) (k a)
  let u := fun a => (X a).carrier
  have raw := h.cell i hi k hk
  obtain ⟨gens,rep⟩ := Pullback.parts u c h.parent.degree
    (Pullback.content u z h.parent.degree raw)
  have rows := (h.transfer (fun a => (c a).generators) gens).append (h.addedRoots i hi)
  have pivot := h.jointAt (fun a => (c a).rep) rep
  exact (raw.iteTop ((Word.bit Γ true).append (Word.append rows pivot)) (Word.bit Γ false)).congr
    (fun a => (X a).enlarged_word (i a) (k a))

theorem reduced :
    Word Γ (fun a => Pullback.reply (X a).a.projectedTop.action ((X a).reduced (i a) (k a))) :=
  QuarticProjection.Cyclic.shorten (fun a => (X a).a.projectedTop.action)
    (fun a => (X a).a.projectedTop.injective)
    (fun a => Tables.Fibers.member (X a).a.projectedTop)
    (fun a => Tables.Fibers.member_spec (X a).a.projectedTop)
    (fun a => (X a).enlarged (i a) (k a)) h.jointDegree (h.enlarged i k hi hk)

end Data
end GI.Quartic.Large.Linear.Jobs.Join
