module

public import Isomorphism.First.Alternative.Short.Compress.Raw

@[expose] public section

/-!
# Reply words of short intersections

Inverting the numbering and projecting the answer back to the source
action fixes every entry and its position. The reply may be forwarded
without testing whether it is a solution.
-/

namespace GI.Faithful

namespace Numbered

variable {G : Type} [Group G] {d n : ℕ} (R : Numbered d n G)

theorem recover_numbered (z : Option (GeneratorCoset R.action.range)) :
    (R.recover z).map (GeneratorCoset.project R.action) =
      z.map (GeneratorCoset.project R.action.range.subtype) := by
  have hf : R.action ∘ R.equiv.symm.toMonoidHom = ⇑R.action.range.subtype :=
    funext R.inverse_spec
  cases z with
  | none => rfl
  | some a =>
    change some (GeneratorCoset.mk ((a.generators.map R.equiv.symm.toMonoidHom).map R.action)
      (R.action (R.inverse a.rep))) = _
    rw [List.map_map,hf,R.inverse_spec]
    rfl

end Numbered

namespace Short

variable {d : ℕ} (r : Short d)

def wireReply (a : r.Reply) : Bits :=
  (Payload.cosetCodec r.sourceDegree).option.put (a.map (GeneratorCoset.project r.onSource))

theorem extract_wire (z : r.internal.Reply) :
    r.wireReply (r.extract z) = r.internal.encodeReply z :=
  congrArg (Payload.cosetCodec r.sourceDegree).option.put (r.numbered.recover_numbered z)

end Short

end GI.Faithful
