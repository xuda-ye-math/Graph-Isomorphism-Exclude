module

public import GIMachine.Quartic.Aligned.Joined.Peel
public import GIMachine.Quartic.Aligned.Joined.Data

@[expose] public section

/-!
# Exact first-column decoding of a restricted answer

A subcoset of the packet lies in the image of its diagonal inclusion
after removing the saved representative. The local decoder needs only
the first permutation block of each row and the stored representative.
-/

namespace GI.RAM.QuarticJoined

open GI.Faithful GI.Faithful.Linked

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (A B : x.Side)

def front : A.Product B →* Perm (s+n) :=
  A.presented.permutation.comp (MonoidHom.fst _ _)

theorem front_apply (g : A.Product B) (i : Fin (s+n)) :
    (A.covers B).action g (Fin.castAdd (s+n) i) = Fin.castAdd (s+n) (front A B g i) :=
  First.Lift.left (A.presented.permutation g.1,B.presented.permutation g.2) i

variable (u : Perm n) (p : A.Packet B u) (z : GeneratorCoset (A.Product B))

theorem within_image (hz : z.solutions ⊆ p.value.solutions) :
    z.solutions ⊆ RightSet ((listGroup p.C.source).map
      (A.commonMap B p.value u p.inside)) p.value.rep := by
  intro y hy
  obtain ⟨g,eg⟩ := A.put_onto B p.value u p.inside (hz hy)
  rw [p.C.generated_source,mem_rightSet]
  exact ⟨g,Subgroup.mem_top _,(mul_inv_eq_iff_eq_mul.mpr eg.symm).symm⟩

theorem take_view (hz : z.solutions ⊆ p.value.solutions) :
    (p.take z).project p.C.host.action = slice (front A B) p.value.rep z := by
  have he := peel p.C.host (A.inverseMap B p.value u p.inside)
    (A.joinMap_injective B p.C p.left p.right) (front A B) (fun _ => rfl)
    p.value.rep z (within_image A B u p z hz)
  exact Option.some.inj he

theorem take_word (hz : z.solutions ⊆ p.value.solutions) :
    present p.C.host (p.take z) =
      (Payload.cosetCodec (s+n)).put (slice (front A B) p.value.rep z) :=
  congrArg (Payload.cosetCodec (s+n)).put (take_view A B u p z hz)

end GI.RAM.QuarticJoined
