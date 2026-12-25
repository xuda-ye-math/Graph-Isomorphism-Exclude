module

public import Isomorphism.First.Enumeration.Projection.Inflation.Chief.Frame
public import GIMachine.First.Direct.Coordinate.Letters

@[expose] public section

/-!
# Reading the action through the original cover

An orbit representative locates the destination component. The residual
conjugation fixes the initial component and gives a permutation of the
letters of the recognized alternating group.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Chief.Recovered.Case

open GI.Tables.Label GI.Tables.Label.Columns First.Affine.Chart.Transport
open GI.Faithful

variable (x : Case) (hs : ¬ x.small)

abbrev natural := x.seed.letters (x.seven hs) (x.frame hs).z.recognize

abbrev degree := x.seed.reps.length * x.letterCount hs

def points : RightAction x.t.J.cover.group (Fin (x.degree hs)) :=
  let c := x.natural hs
  have : IsSimpleGroup (Decode.Alt c.v) := alternatingGroup.isSimpleGroup c.enough
  have : Group.IsPerfect (Decode.Alt c.v) := GI.Alternating.perfect c.enough
  Letters.points (v := c.v) c.large (First.Affine.Chart.Transport.action x.context c.coordinates)

theorem action_point (g : x.t.J.cover.group) (y : Fin (x.degree hs)) :
    (x.points hs).act y g = Columns.tag (dest x.context (column y) g)
      ((x.frame hs).perm (turn x.seed (normalizer x.context (column y) g)
        (fixed x.context (column y) g)) (point y)) := by
  let c := x.natural hs
  let j : x.seed.T ≃* Decode.Alt c.v := (x.frame hs).z.recognize
  let v := c.large
  have : IsSimpleGroup (Decode.Alt c.v) := alternatingGroup.isSimpleGroup c.enough
  have : Group.IsPerfect (Decode.Alt c.v) := GI.Alternating.perfect c.enough
  let δ := First.Affine.Chart.Transport.action x.context c.coordinates
  let i := column y
  have hm := moved x.context i g
  have htgt := target x.seed j c.coordinates (split_iso_insert x.seed j)
    (Letters.marker v) (Letters.marker_ne v) i _ g hm
  have hp := transport x.seed j c.coordinates (split_iso_insert x.seed j)
    (Letters.marker v) (Letters.marker_ne v) i _ g hm
  change Columns.tag (Letters.next v δ i g) (Letters.letter v δ i g (point y)) = _
  erw [Letters.next, Letters.letter, htgt, hp]
  rfl

def table (g : x.t.J.cover.group) := x.action.act (x.B.cover.project g)

theorem large_table (g : x.t.J.cover.group) :
    (Codec.permutation (x.degree hs)).put ((x.points hs).toPerm g) =
      (Codec.permutation x.action.n).put (x.table g) := by
  unfold table
  rw [x.large_action hs]
  rfl

theorem small_table (h : x.small) (g : x.t.J.cover.group) :
    (Codec.permutation (Chief.degree x.context)).put ((Chief.points x.context).toPerm g) =
      (Codec.permutation x.action.n).put (x.table g) := by
  unfold table
  rw [x.small_action h]
  rfl

end GI.RAM.QuarticProjection.Inflation.Chief.Recovered.Case
