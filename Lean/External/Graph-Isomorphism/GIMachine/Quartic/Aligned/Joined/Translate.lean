module

public import GIMachine.Quartic.Aligned.Joined.Diagonal

@[expose] public section

/-!
# Identification with the return map of a normalized packet

Both sides use the original top numbering and the same ambient
point action. Thus a common element writes two equal tables. This
holds even for replies that fail the semantic meeting conditions.
-/

namespace GI.RAM.QuarticJoined.Diagonal

open GI.Faithful GI.Faithful.Linked

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q}
    (A B : x.Side) (u : Perm n) (p : A.Packet B u)

theorem paired (g : p.C.group) :
    (A.covers B).action (A.commonMap B p.value u p.inside g) =
      copy (p.C.host.action g) := rfl

def source (w : Answer p.C.group) :=
  input ((A.covers B).action p.value.rep) (w.map (GeneratorCoset.project p.C.host.action))

theorem restore_exact (w : Answer p.C.group) :
    encode (transform ((A.covers B).action p.value.rep)
      (w.map (GeneratorCoset.project p.C.host.action))) =
      reply (A.covers B) (A.restorePair B p.value u p.inside w) := by
  cases w with
  | none => rfl
  | some w =>
    let f := A.commonMap B p.value u p.inside
    let M := A.covers B
    change encode (some ⟨compressGenerators ((w.generators.map p.C.host.action).map copy),
      copy (p.C.host.action w.rep) * M.action p.value.rep⟩) =
      encode (some ⟨(Tables.Fibers.compress M (w.generators.map f)).map M.action,
        M.action (f w.rep * p.value.rep)⟩)
    rw [Tables.Fibers.compress_map,List.map_map,List.map_map,map_mul]
    rfl

end GI.RAM.QuarticJoined.Diagonal
