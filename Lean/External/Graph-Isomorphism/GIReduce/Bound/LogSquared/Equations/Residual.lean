module

public import GIReduce.Bound.LogSquared.Equations.Screen

@[expose] public section

/-!
# Only a moving linear comparison or a visible perfect layer remains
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

open GI.Vector.Affine

structure Hard (q : Affine.Raw.Item F hd) (k : ℕ) : Prop where
  large : ¬ Fits q k
  wide : q.task.leaf.job.WideOrbit (cap g hd)

theorem cap_pos : 0 < cap g hd := LogSquaredBudget.positive _ _ _ _

inductive Request (q : Affine.Raw.Item F hd) (k : ℕ) where
  | linear (h : Hard q k) (v : q.task.leaf.frame.V)
      (hv : q.task.leaf.job.origin = some v) (left : v ≠ 0)
      (right : q.task.leaf.job.target + v ≠ 0)
  | perfect (h : Hard q k) (z : q.task.leaf.job.Seed)
      (hn : ¬ Principal q.task.leaf.frame.action q.task.leaf.job.f)

def request (h : Hard q k) (z : q.task.leaf.job.Shape) : Request q k :=
  match z with
  | .linear v hv =>
    let h' := h.wide.moving (cap_pos) v hv
    .linear h v hv h'.1 h'.2
  | .perfect w hn => .perfect h w hn

abbrev Remaining (go : Respond R e X c w u (Sum.inl y)) (hd : 5 ≤ d) (F : Frame g)
    (k work calls : ℕ) :=
  ∀ q : Affine.Raw.Item F hd, Request q k → Result go q work calls

def screenResult (hl : ¬ Fits q k) (next : Remaining go hd F k work calls) :
    Result go q work calls :=
  match (screen q).out with
  | .inl z => Fragment.terminal go (.done z.answer)
      (fun _ _ _ => ⟨z.correct,z.short⟩) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
  | .inr z => next q (request q ⟨hl,z.2.down⟩ z.1)


end GI.LogSquared.Wide.Equations
end
