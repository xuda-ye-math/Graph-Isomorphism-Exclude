module

public import GIReduce.Bound.LogSquared.Stages.Room

@[expose] public section

/-!
# One charged terminal test or one real return to the ordinary solver
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Stages
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}}
open GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage

open GI.Tables
namespace Return
variable {v : Internal d} {H : Frame v}
    (main : GI.CFSG) (h : Track.Reaches R e (ordinary H)) (hc : v.Compact)

variable (r : Reserve R e c u)
include main h hc r in
theorem space : Zero.Space R c u H where
  bits := (Nat.pow_le_pow_left (size main h hc) _).trans r.bits
  ambient := (ambient main h).trans (Nat.mul_le_mul_left _ r.ambient)
  index ht := by
    have hb := top_bound main h
    rw [ht,Nat.zero_add] at hb
    exact hb.trans (Nat.pow_le_pow_right (by unfold CurrentTop.parameter; omega) r.index)
  compact hj := (source main h hc hj).trans (Nat.pow_le_pow_right (by omega) r.degree)

variable {node : Track.Ticket R e ⊕ X.Job} {s : Mixed.State}
    (go : Respond R e X c w u node) (reach : Track.Reaches R e s)
    (hl : (Track.family R e X).label node = s.label)
    (he : H.Exact) (edge : Mixed.Edge d (Track.weight d e) s (ordinary H))

def port (hp : 0 < H.taskMass) : (Track.family R e X).Port node v.Reply v.Good H.taskMass :=
  Track.returnPort _ (Track.Ticket.resume reach H he hp hc edge) (by rw [hl]; exact edge.step)

def descend (hd : 5 ≤ d) (a : ℕ) :
    Fragment go v.Reply v.Good True H.taskMass 0 (returnCost j e a) 1 := by
  have hx : Track.Reaches R e (ordinary H) := .extend reach edge
  exact (Zero.choose H go (space main hx hc r) hd a (port hc reach hl he edge)).price
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (size main hx hc) _) _))
    le_rfl

end Return

end GI.LogSquared.Wide.Stages
end
