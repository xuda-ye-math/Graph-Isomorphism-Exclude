module

public import GIMachine.Quartic.Aligned.Joined.Layout
public import GIMachine.Quartic.Aligned.Common.Transport
public import GIMachine.Quartic.Aligned.Common.Decoder
public import GIMachine.First.Factor.Transport.Projection

@[expose] public section

/-!
# A normalized packet as a visible two-column action

Projection to the second half gives exactly the ordered common
generator list. The column pair of a common permutation and its
top action transports the kernel chain without changing its order.
There is no assumption on the length of the source generator list.
-/

noncomputable section

namespace GI.RAM.QuarticJoined

open Formula First First.Image GI.Faithful GI.Faithful.Linked

namespace Layout

variable (D : Layout)

open GI.RAM.Quartic.Aligned.Common

def back : D.Y →* Perm D.t := D.B.presented.permutation.comp (MonoidHom.snd _ _)

def pair : D.Y →* Factor.Column D.t D.t :=
  D.A.presented.permutation.prodMap D.B.presented.permutation

theorem pair_eq (g : D.Y) :
    D.M.action g = Factor.encodeColumn D.t D.t (D.pair g) :=
  Decoder.sum_eq (D.pair g)

variable (z : D.Coset)

abbrev H := (D.C z).group
abbrev parent := (D.C z).host.action
abbrev topAction := (D.C z).numbered.action
abbrev project := (D.C z).projection.top
abbrev column := (D.parent z).prod ((D.topAction z).comp (D.project z))
abbrev input := (D.C z).source
abbrev genes := (D.input z).map (D.parent z)
abbrev domain := (D.input z).map (D.column z)
abbrev R := (D.project z).ker
abbrev roots := (D.C z).presented.roots
abbrev rows := (D.roots z).map ((D.parent z).comp (D.R z).subtype)
abbrev raw := Lifts.kernelList (D.parent z) (D.topAction z) (D.project z) (D.input z)
abbrev cuts := (D.raw z).map (D.column z)

theorem genes_back : D.genes z = z.generators.map D.back := by
  let C := D.C z
  have h := viewed_list C.group C.generators C.generated D.x.permutation
  refine h.trans ?_
  change (z.generators.map (D.A.rightMap D.B)).map D.x.permutation = _
  rw [List.map_map]
  rfl

theorem read_top (g : D.H z) (i : Fin D.s) :
    D.parent z g (Fin.castAdd D.n i) =
      Fin.castAdd D.n (D.topAction z (D.project z g) i) :=
  Lift.left (D.topAction z (D.project z g),(D.C z).projection.points g) i

theorem kernel_eq : D.cuts z = Factor.kernel (D.domain z) := by
  have ht : Sift.Transport
      ((RightAction.ofPerm (D.parent z)).sum
        (RightAction.ofPerm ((D.topAction z).comp (D.project z))))
      (Factor.action D.t D.s) (D.column z) (Equiv.refl _) := by
    rintro (i | i) g <;> rfl
  have e := ht.fastPointwise (Factor.initial D.t D.s) (Factor.rest D.t D.s) (D.input z)
  simpa only [Equiv.coe_refl,List.map_id] using! e

theorem kernel_rows : D.rows z = (D.raw z).map (D.parent z) :=
  viewed_list (D.R z) (D.raw z) (D.C z).presented.input.kernel_eq (D.parent z)

end Layout
end GI.RAM.QuarticJoined
