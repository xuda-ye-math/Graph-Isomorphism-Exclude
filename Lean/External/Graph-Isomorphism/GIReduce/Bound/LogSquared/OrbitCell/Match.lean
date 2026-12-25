module

public import GIReduce.Bound.LogSquared.OrbitCell.Width

@[expose] public section

/-!
# Charge the whole marked action against the local degree allowance
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.OrbitCell
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Abelian.Types GI.Height GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage
variable (ha : ¬ q.task.topOnly F)
    (hi : q.Inside (F.partSlice (some false)) F.leftover) (main : GI.CFSG)

open Focused GI.LogSquared.Affine.Marker
variable (hs : Mixed.Source y.frame F) (hwid : ShortClass.degreePower+1 ≤ e)
    (z : q.task.leaf.job.Seed)
    (hn : ¬ GI.Vector.Affine.Principal q.task.leaf.frame.action q.task.leaf.job.f)
    (O : q.task.OrbitRows F z) (r : Affine.Marker z (z.orbitRep (q.task.gamma F) O))

open GI.Faithful.Linked
variable {G : Type} [Group G] {s N : ℕ} (T : Numbered d s G)
    (hl : s ≤ Early.letters R)

include hl in
def fit : Input.MovingRows.Fit T (Early.letters R) Unit where
  split := Table.Local.Split.allLocal T T.action T.injective le_rfl
  small := hl.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
  bound := (Table.Local.Split.allLocal_log T T.action T.injective le_rfl).le.trans (Nat.zero_le _)

include main hl in
def localMatch (y : Track.Ticket R e) (U : Early.Space R c w u N e)
    (B : TablesAt R c w u N work calls) (x : Tables.Input G)
    (hx : x.measure T ≤ N) : Match R c w u work calls s x :=
  B (fit T hl).split x hx
    ((Equations.headCapacity (G := Unit) main y U (by simp)).fits (fit T hl) x hx)


end GI.LogSquared.Wide.OrbitCell
end
