module

public import GIReduce.Bound.Ordinary.Elementary.Cases
public import GIReduce.Bound.LogSquared.Equations.Install

@[expose] public section

/-!
# The top-only case requires a genuinely large top
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Equations
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

namespace Request
variable {q} (z : Request q k)

def shape : q.task.leaf.job.Shape := match z with
  | .linear _ v h .. => .linear v h
  | .perfect _ w h => .perfect w h

include z in
theorem hard : Hard q k := by
  cases z <;> assumption

variable (ht : F.Exact) (ho : q.task.topOnly F)

def through := q.task.through F ht z.shape ho

theorem size : (z.through ht ho).frame.Bounds (g.single hd).measure := by
  apply (z.through ht ho).size q.task.leaf.size
  have he := (g.single hd).degree_le
  change g.degree + 1 + 2 ≤ (g.single hd).measure at he
  exact F.degree_le.trans ((by omega : g.degree ≤ (g.single hd).measure).trans
    (Nat.le_self_pow (by decide) _))

include z ht ho in
theorem large_top : cap g hd < 2^F.topLog := by
  have hv := z.hard.wide.large_image _ (z.through ht ho).silent
  exact hv.trans_le ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (q.task.top_size F ht))

include z ht in
theorem active (h : 2^F.topLog ≤ cap g hd) : ¬ q.task.topOnly F :=
  fun ho => (z.large_top ht ho).not_ge h

include z ht in
theorem moving (h : 2^F.topLog ≤ cap g hd) : q.task.localImage F ≠ ⊥ :=
  (q.task.local_active F (z.active ht h)).1

end Request


end GI.LogSquared.Wide.Equations
end
