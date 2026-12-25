module

public import GIReduce.Bound.LogSquared.Labels.Margin
public import GIReduce.Table.Fixed.Joint.Natural

@[expose] public section

/-!
# Two natural columns without a lower bound on the image order

Only nontriviality of the row orbit is needed to show that some
letter is active. The bound on the number of factors is used later,
when setting aside space for both copies of the action.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Labels
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)

open GI.ChiefStep GI.Tables.Fixed GI.Tables.Fixed.Joint
open GI.Tables.Label GI.Tables.Label.Decode
variable {H : Type} [Group H] {x : Joint.Section d s H}
    (z : LettersFactor x) (hd : 5 ≤ d) (hx : 1 < x.degree)

def column : Column x :=
  letI : IsSimpleGroup (Alt z.v) := alternatingGroup.isSimpleGroup z.enough
  letI : Group.IsPerfect (Alt z.v) := GI.Alternating.perfect z.enough
  let δ := x.conjugation z.coordinates
  let A := GI.Tables.Label.Marks.marked (x.M z.coordinates)
  let ρ := Letters.points z.large δ
  have hf : x.D ⊓ ρ.atPoints A ≤ x.L := by
    intro g hg
    apply (x.code_mem z.coordinates g hg.1).mp
    exact GI.Tables.Label.Marks.detect (x.M z.coordinates) z.large δ g _
      (x.conjugate_inner z.coordinates g hg.1) hg.2
  { n := z.count * z.v
    points := ρ
    m := z.count
    parents := Letters.parents z.large δ
    layer := Letters.layer z.large δ
    active := A
    width := 20 * (1 + Nat.clog 2 x.n)
    mode := .letters (fun i => (Letters.short z.large δ i).trans (z.degree hd))
      (GI.Tables.Label.Marks.thin (x.M z.coordinates) (x.coordinate_index z.coordinates))
    positive := Section.active_positive hx hf
    stable := preserves_of_act fun g hg =>
      GI.Tables.Label.Marks.stable (x.M z.coordinates) z.large δ g (x.M_stable z.coordinates g hg)
    detect := hf }


def columns := (column z hd hx).labels

theorem points (hs : Factor.ShortPower x.B x.U N) :
    (columns z hd hx).n ≤ Labels.allowance d N := by
  let : IsSimpleGroup (Alt z.v) := alternatingGroup.isSimpleGroup z.enough
  let : Group.IsPerfect (Alt z.v) := GI.Alternating.perfect z.enough
  calc
    _ = 2 * (z.count * z.v) := rfl
    _ ≤ 2 * ((3 * Nat.clog 2 N) * d) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (x.width z.coordinates hs) (z.degree hd))
    _ = Labels.allowance d N := by unfold Labels.allowance; ring

end GI.LogSquared.Wide.Labels
end
