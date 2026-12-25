module

public import GIReduce.Bound.Height.Refine.Ready
public import GIReduce.Bound.Height.AlignedTables.Quartic.Common.Top

@[expose] public section

/-!
# Top surjectivity at the fixed point

An independent envelope records the possible tops explicitly. This
also handles an empty row index type, where the row conditions alone
carry no information about possible tops.
-/

namespace GI.Faithful.Linked.Presented.Side

open Function

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (A B : x.Side)
    (z : GeneratorCoset (A.Product B)) (u : Perm n)
    (hz : z.solutions ⊆ A.equality B u)

theorem fixed_top (X : Set (A.Product B)) (hx : X ⊆ z.solutions)
    (he : z.solutions ⊆ A.envelope B u X)
    (U : GeneratorCoset (A.normalized B z).group)
    (hu : U.solutions = A.put B z u hz ⁻¹' X) :
    Surjective ((A.normalized B z).projection.top.comp (listGroup U.generators).subtype) := by
  let C := A.normalized B z
  intro q
  obtain ⟨g,hg⟩ := C.projection.onto (q * C.projection.top U.rep)
  obtain ⟨p,hp,ht⟩ := (he (A.put_mem B z u hz g)).2.1
  obtain ⟨w,rfl⟩ := A.put_onto B z u hz (hx hp)
  have hw : w ∈ U.solutions := by rw [hu]; exact hp
  have heq : C.projection.top w = C.projection.top g :=
    Subtype.ext ((A.translated_top B z (A.commonMap B z u hz w)
      (A.commonMap B z u hz g)).mp ht)
  refine ⟨⟨w*U.rep⁻¹,hw⟩,?_⟩
  change C.projection.top (w*U.rep⁻¹) = q
  rw [map_mul,map_inv,heq,hg,mul_inv_cancel_right]

namespace Join.Correct

variable [Finite G] {A B u} {Φ : ℝ} {J : A.Join B Φ}
    {l : A.Ready B u} (h : J.Correct l)

include h

theorem first_top :
    Surjective (l.packet.C.projection.top.comp (listGroup l.first.generators).subtype) :=
  A.fixed_top B l.packet.value u l.packet.inside (J.firstSet l.packet.value)
    (fun _ h => h.1) h.fixed.left l.first
    (h.first.trans (J.first_preimage l.packet.value u l.packet.inside).symm)

theorem second_top :
    Surjective (l.packet.C.projection.top.comp (listGroup l.second.generators).subtype) :=
  A.fixed_top B l.packet.value u l.packet.inside (J.secondSet l.packet.value)
    (fun _ h => h.1) h.fixed.right l.second
    (h.second.trans (J.second_preimage l.packet.value u l.packet.inside).symm)

end Join.Correct
end GI.Faithful.Linked.Presented.Side
