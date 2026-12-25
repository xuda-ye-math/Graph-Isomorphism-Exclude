module

public import GIReduce.Bound.LogSquared.Active.Address
public import GIReduce.Bound.LogSquared.Equations.Branches

@[expose] public section

/-!
# Installing the guarded branches at one ordinary ticket
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Active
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

open GI.Vector.Affine

abbrev Linear (y : Track.Ticket R e) (go : Respond R e X c w u (Sum.inl y))
    (hd : 5 ≤ d) (k work calls : ℕ) :=
  ∀ {g : Internal d} (F : Frame g), Mixed.Source y.frame F → F.Exact →
    g.measure ≤ Cost.extent j e ^ 10 → ∀ q : Affine.Raw.Item F hd,
    q.Inside (F.partSlice (some false)) F.leftover → ∀ ha : ¬ q.task.topOnly F,
    q.task.LinearEdges F q.inside ha (Track.weight d e) y.frame →
    Equations.Hard q k → ∀ v, q.task.leaf.job.origin = some v → v ≠ 0 →
    q.task.leaf.job.target + v ≠ 0 → Equations.Result go q work calls

abbrev TablesAt (y : Track.Ticket R e) (c : Rules) (hd : 5 ≤ d) (w u k work calls : ℕ) :=
  ∀ {g : Internal d} (F : Frame g), Mixed.Source y.frame F → F.Exact →
    g.measure ≤ Cost.extent j e ^ 10 → ∀ q : Affine.Raw.Item F hd,
    q.Inside (F.partSlice (some false)) F.leftover → ¬ q.task.topOnly F →
    Equations.Hard q k → ∀ z : q.task.leaf.job.Seed,
    ¬ Principal q.task.leaf.frame.action q.task.leaf.job.f →
    First q z R c w u work calls

variable (he : ShortClass.degreePower+1 ≤ e) (inc : (packets R e hd).Inclusion X)
    (fee : ℕ) (linear : Linear y go hd k work calls)
    (tables : TablesAt y c hd w u k work calls)

def branches : Equations.LocalCases y go hd k (fee+(work+fee)) calls := by
  intro g F hs ht hg q req ha
  apply guarded go q fee
  intro hi
  cases req with
  | linear h v hv hl hr =>
    exact (linear F hs ht hg q hi ha (edges q ha hi main hs ht) h v hv hl hr).price
      (Nat.le_add_right _ _) le_rfl
  | perfect h z hn =>
    let r := Affine.select z (z.orbitRep (q.task.gamma F) (base q z)) main
    exact perfect go q z hn r (tables F hs ht hg q hi ha h z hn)
      (send q ha hi main hs ht hg he inc z hn r) fee


end GI.LogSquared.Wide.Active
end
