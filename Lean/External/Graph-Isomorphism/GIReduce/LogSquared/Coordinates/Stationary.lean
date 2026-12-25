module

public import GIReduce.LogSquared.Coordinates.Representative

@[expose] public section

/-!
# Propagating one stationary action to all slot transitions
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Coordinates.SlotOrbit

variable {G X : Type} [Group G] {Y : X → Type} [∀ i, AddCommGroup (Y i)]
    [∀ i, Module E (Y i)] [∀ i, FiniteDimensional E (Y i)]
    {M : TensorMotion E Y G} (O : SlotOrbit M.π) {A : O.Rep → Type} [∀ j, Group (A j)]
    (R : ∀ j, Normalized E (A j) (Y (O.embed j)))


namespace Representatives

variable {O R} {chosen : O.Rep → Prop} [DecidablePred chosen]
    (B : Representatives O R chosen)
    (q : ∀ j, SlotOrbit.Fix M.π (O.embed j) →* A j)
    (hs : Stationary M O id q R)

include hs

theorem transitions (g : G) (x : X) :
    Aligned (M.lift g x) (B.table (M.π g x)) (B.table x) := by
  classical
  rw [B.table_eq _ (O.kind x) (O.kind_stable g x),B.table_eq x _ rfl,atKind,atKind]
  by_cases h : chosen (O.kind x)
  · rw [dite_eq_left h,dite_eq_left h]
    obtain ⟨c,hc⟩ := transition_factor M O id (fun _ _ => rfl) q R hs g x
    refine Aligned.refine _ _ _ _ (q _ (O.transitions.step _ g x rfl)) c ?_
    intro z
    let v : ∀ a, Y a := Function.update (fun _ => 0) (M.π g x) z
    have hv : v (M.π g x) = z := Function.update_self ..
    rw [← hv]
    exact hc v
  rw [dite_eq_right h,dite_eq_right h]
  exact Aligned.keep

def moving (T : SimpleSlots M) (safe : ∀ j, chosen j → ¬ T.C (O.embed j)) :
    Moving T where
  rows := B.table
  keep x hx := by
    have hn : ¬chosen (O.kind x) := by
      intro h
      apply safe _ h
      rw [← O.kind_target]
      exact (T.stable _ x).mpr hx
    rw [table,atKind,dite_eq_right hn]
  arrows := B.transitions q hs

end Representatives
end

end GI.LogSquared.Coordinates

