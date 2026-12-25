module

public import GIMachine.First.Direct.Coordinate.Action
public import GIMachine.First.Direct.Frame

@[expose] public section

/-!
# Point action on alternating letters

A normalizer of the first factor acts on its preimage subgroup by
the same conjugation. The projected automorphism therefore suffices
to compute every local letter permutation from the sample.
-/

noncomputable section

namespace GI.RAM.First.Direct.Coordinate

open Formula GI.Tables GI.Tables.Fixed.Joint GI.Tables.Label GI.Tables.Label.Columns

section Geometry

variable {H : Type} [Group H] {d s a : ℕ} {x : Section d s H}
    (w : x.Seed) (hd : 5 ≤ d) (bound : Simple.ExceptionalOrder.{0} d a)
    (hl : ¬ w.order ≤ (Scales.mk d).P ^ Simple.sparseExponent a 0)

def letterRule : Rule w (natural w hd bound hl).v :=
  fun g hf => (frame w hd bound hl).perm (Affine.Chart.Transport.turn w g hf)

theorem realizes_letters {N k : ℕ} (hw : x.Wide N k) :
    Realizes w (letterRule w hd bound hl) ((natural w hd bound hl).column hd hw).points := by
  let c := natural w hd bound hl
  let j : w.T ≃* Decode.Alt c.v := (frame w hd bound hl).z.recognize
  let v := c.large
  have : IsSimpleGroup (Decode.Alt c.v) := alternatingGroup.isSimpleGroup c.enough
  have : Group.IsPerfect (Decode.Alt c.v) := GI.Alternating.perfect c.enough
  let δ := Affine.Chart.Transport.action x c.coordinates
  intro g y
  let i := column y
  have hm := located w i g.val
  have htgt := Affine.Chart.Transport.target w j c.coordinates
    (Affine.Chart.Transport.split_iso_insert w j) (Letters.marker v) (Letters.marker_ne v)
    i _ g.val hm
  have hp := Affine.Chart.Transport.transport w j c.coordinates
    (Affine.Chart.Transport.split_iso_insert w j) (Letters.marker v) (Letters.marker_ne v)
    i _ g.val hm
  change tag (Letters.next v δ i g.val) (Letters.letter v δ i g.val (point y)) = _
  erw [Letters.next,Letters.letter,htgt,hp]
  rfl

def turnLift (g : H) (hf : w.moved g = w.T) (y : w.K) : w.K :=
  ⟨x.move g y.val,by
    apply (le_of_eq w.pull)
    rw [Subgroup.mem_comap,x.move_project]
    have he : x.shift g (x.project y.val) ∈ w.moved g :=
      Subgroup.mem_map_of_mem _ (show x.project y.val ∈ w.T from
        Subgroup.mem_map_of_mem _ y.property)
    exact hf ▸ he⟩

theorem turn_project (g : H) (hf : w.moved g = w.T) (y : w.K) :
    (frame w hd bound hl).π (turnLift w g hf y) =
      Affine.Chart.Transport.turn w g hf ((frame w hd bound hl).π y) :=
  Subtype.ext (x.move_project g y.val)

theorem frame_act (y : w.K) :
    (frame w hd bound hl).act y = x.base.action y.val.val := by
  change (RightAction.ofPerm x.upperBase.action).toPerm y.val = _
  rw [RightAction.toPerm_ofPerm]
  rfl

theorem lift_action (g : H) (hf : w.moved g = w.T) (y : w.K) :
    x.base.action (turnLift w g hf y).val.val =
    (x.base.action g)⁻¹ * x.base.action y.val.val * x.base.action g := by
  change x.base.action (MulAut.conjNormal g⁻¹ y.val).val =
    (x.base.action g)⁻¹ * x.base.action y.val.val * x.base.action g
  rw [MulAut.conjNormal_apply,map_mul,map_mul,map_inv,inv_inv]

end Geometry

end GI.RAM.First.Direct.Coordinate
