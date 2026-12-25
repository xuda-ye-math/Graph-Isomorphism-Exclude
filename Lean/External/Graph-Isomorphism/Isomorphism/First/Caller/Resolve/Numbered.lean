module

public import GIReduce.Bound.Intersection.Numbered
public import GIMachine.Window.Canonical

@[expose] public section

/-!
# Exact data for one faithful reduction

The right-to-left compression scans make the same decisions before
and after passing to the numbered range. Conversely the prescribed
inverse-image map followed by numbering is the identity on every
representative and generator of a returned coset.
-/

namespace GI.Faithful.Numbered

variable {d n : ℕ} {G : Type} [Group G] (R : Numbered d n G)

theorem visible_compression (xs : List G) :
    (compressWith R.member (xs.map R.action.rangeRestrict)).map R.action.range.subtype =
      compressGenerators (xs.map R.action) := by
  have h := RAM.Window.compress_map R.action.range.subtype R.action.range.subtype_injective
    R.member_spec groupMember_spec (xs.map R.action.rangeRestrict)
  rw [List.map_map] at h
  exact h.symm

theorem visible_pack (a : GeneratorCoset G) :
    (R.pack a).project R.cover.group.subtype =
      ⟨compressGenerators (a.generators.map R.action),R.action a.rep⟩ := by
  exact congrArg (fun xs => GeneratorCoset.mk xs (R.action a.rep))
    (R.visible_compression a.generators)

theorem visible_request (a b : GeneratorCoset G) :
    (R.request a b).payload =
      ⟨n,compressGenerators (R.gens.map R.action),[],
        ⟨compressGenerators (a.generators.map R.action),R.action a.rep⟩,
        ⟨compressGenerators (b.generators.map R.action),R.action b.rep⟩⟩ := by
  change Payload.mk n
    ((compressWith R.member (R.gens.map R.action.rangeRestrict)).map R.action.range.subtype,
      [],(R.pack a).project R.cover.group.subtype,(R.pack b).project R.cover.group.subtype) = _
  rw [R.visible_compression,R.visible_pack,R.visible_pack]

theorem visible_lift (a : GeneratorCoset R.action.range) :
    (a.project R.equiv.symm.toMonoidHom).project R.action =
      a.project R.action.range.subtype := by
  have h : R.action ∘ R.equiv.symm.toMonoidHom = R.action.range.subtype := by
    funext x
    exact R.inverse_spec x
  have he : R.action (R.equiv.symm.toMonoidHom a.rep) = a.rep.val := R.inverse_spec _
  simp only [GeneratorCoset.project,List.map_map,h,he]
  rfl

theorem visible_recover (a b : GeneratorCoset G) (r : (R.request a b).Reply) :
    (R.recover r).map (GeneratorCoset.project R.action) = (R.request a b).numberedReply r := by
  cases r with
  | none => rfl
  | some z => exact congrArg some (R.visible_lift z)

theorem visible_reply (a b : GeneratorCoset G) (r : (R.request a b).Reply) :
    (Payload.cosetCodec n).option.put ((R.recover r).map (GeneratorCoset.project R.action)) =
      (R.request a b).encodeReply r :=
  congrArg (Payload.cosetCodec n).option.put (R.visible_recover a b r)

end GI.Faithful.Numbered
